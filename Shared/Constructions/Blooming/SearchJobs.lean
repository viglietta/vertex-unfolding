import Blooming.SearchBatch

namespace Bloom.Search.Binary
open Bridge SingleCut
variable {n : Nat}

def ticket (a : Raw n) (m : Mode) (l : Nat) (z : Word) : Option Word :=
  match Controller.request n (z.take (10*(n+2))) with
  | none => none
  | some (s,t) =>
    match candidate s t with
    | none => none
    | some i => some ((batch m a s i).take (limit l))

def job (m : Mode) (w z : Word) := ticket (parse w).2 m w.length z

def prompt (m : Mode) (w z : Word) := (job m w z).getD []

theorem job_size (m : Mode) (w z : Word) :
    (prompt m w z).length ≤ limit w.length := by
  unfold prompt job ticket
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · exact List.length_take_le _ _

def next (m : Mode) (w z : Word) (result : Bool) :=
  let k := (parse w).1
  let size := 10*(k+2)
  Controller.resume k (z.take size) ((job m w z).isSome && !result) ++ z.drop size

def test (solver : Word → Bool) (m : Mode) (w : Word) :=
  gate solver m w.length (parse w).2

def change (solver : Word → Bool) (m : Mode) (w : Word) := Controller.step (test solver m w)

theorem change_eq (solver : Word → Bool) (m : Mode) (w z : Word) :
    change solver m w z = next m w z (solver (prompt m w z)) := by
  simp only [change,next,Controller.step,Controller.rewriteBlock]
  congr 2
  unfold prompt job ticket
  generalize Controller.request _ _ = p
  rcases p with _|⟨s,t⟩
  · rfl
  · simp only [Controller.answer,test,gate]
    cases candidate s t <;> rfl

abbrev EdgeTest := (w : Word) → Pose (parse w).1 → Pose (parse w).1 → Bool

namespace ControllerRun
variable (edgeAt : EdgeTest)
def verdict (w : Word) :=
  let k := (parse w).1
  Space.path (edgeAt w) (Masks.decode k) k (folded k) (flat k)

def Executed (w : Word) :=
  Reach (Controller.Step (edgeAt w)) (start w)

theorem complete (w : Word) :
    ∃ z, Executed edgeAt w z ∧ output w z = some (verdict edgeAt w) := by
  let k := (parse w).1
  exact ⟨_,Controller.forward Space.Fits.empty
    (Space.runs (edgeAt w) (Masks.decode k) k k (folded k) (flat k) []),
    Controller.halt_iff.mpr rfl⟩

theorem work {w z : Word}
    (h : Executed edgeAt w z) : z.length ≤ 5*(w.length+1)*(w.length+2) := by
  let k := (parse w).1
  have small : k ≤ w.length := Nat.min_le_right _ _
  apply Nat.le_trans (Controller.workspace (m:=k) (s := (.run k (folded k) (flat k), []))
    (e:=edgeAt w) Space.Fits.empty h)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.add_le_add_right small 1))
    (Nat.add_le_add_right small 2)

end ControllerRun

abbrev decision (solver : Word → Bool) (m : Mode) :=
  ControllerRun.verdict (test solver m)

theorem decision_iff {solver : Word → Bool} (spec : ∀ w, solver w = true ↔ Disjunction w)
    (m : Mode) (d : Target.Drawing n) :
    decision solver m d.word = true ↔ Target.Wins d m := by
  rw [decision,ControllerRun.verdict]
  unfold test
  rw [parse_ok]
  dsimp only
  rw [Space.path_iff _ _ _ Masks.surjective]
  unfold Target.Wins Motion.Success
  generalize folded n = a, flat n = b
  constructor
  · intro h
    induction h with
    | refl => exact .stay _
    | step e _ ih => exact .step ((gate_ok spec m d _ _).mp e) ih
  · intro h
    induction h with
    | stay => exact .refl _
    | step e _ ih => exact .step ((gate_ok spec m d _ _).mpr e) ih

end Bloom.Search.Binary
