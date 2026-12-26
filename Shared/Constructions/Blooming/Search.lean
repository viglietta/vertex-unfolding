import Blooming.SearchSize
import Bridge.Controller

namespace Bloom.Search
open Spatial SingleCut
open Bridge
variable {n : Nat} {r : Packet n} {D : Solid n}

abbrev Solver := ∀ m : Nat, Table m → Block m → Bool
def Exact (solve : Solver) :=
  ∀ m d b, solve m d b = true ↔ Feasible d b

def check (solve : Solver) (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) : Bool :=
  ! (query r.tree m s i).any (solve n r.data)

def adjacent (solve : Solver) (r : Packet n) (m : Mode) (s z : Pose n) : Bool :=
  (List.finRange n).any fun i => decide (z = toggle s i) && check solve r m s i

def decidePath (solve : Solver) (r : Packet n) (m : Mode) : Bool :=
  Space.path (adjacent solve r m) (Masks.decode n) n (folded n) (flat n)

variable {solve : Solver}
theorem check_iff (answer : Exact solve) (rep : Represents r D)
    (m : Mode) (s : Pose n) (i : Fin n) :
    check solve r m s i = true ↔ legal D m s i := by
  have no : (query r.tree m s i).any (solve n r.data) = true ↔ ¬ legal D m s i := by
    simp only [List.any_eq_true,answer n r.data,illegal_iff_exists_reals rep,Sat]
  rw [check,Bool.not_eq_true',← Bool.not_eq_true,no,not_not]

theorem adjacent_iff (answer : Exact solve) (rep : Represents r D)
    (m : Mode) (s z : Pose n) :
    adjacent solve r m s z = true ↔ Motion.Arc (legal D m) s z := by
  simp [adjacent,check_iff answer rep,Motion.Arc]

theorem decide_iff (answer : Exact solve) (rep : Represents r D) (m : Mode) :
    decidePath solve r m = true ↔ Motion.Success (legal D m) := by
  rw [decidePath,Space.path_iff _ _ _ Masks.surjective]
  constructor
  · intro p
    unfold Motion.Success
    generalize folded n = a, flat n = b at *
    induction p with
    | refl => exact .stay _
    | step e _ ih => exact .step ((adjacent_iff answer rep _ _ _).mp e) ih
  · intro p
    unfold Motion.Success at p
    generalize folded n = a, flat n = b at *
    induction p with
    | stay => exact .refl _
    | step e _ ih => exact .step ((adjacent_iff answer rep _ _ _).mpr e) ih

def initial (n : Nat) : Controller.Word :=
  Controller.encode (m:=n) (.run n (folded n) (flat n), [])

def Run (solve : Solver) (r : Packet n) (m : Mode) :=
  Reach (Controller.Step (adjacent solve r m)) (initial n)

theorem returns (solve : Solver) (r : Packet n) (m : Mode) :
    Run solve r m (Controller.encode (m:=n) (.done (decidePath solve r m),[])) :=
  Controller.forward Space.Fits.empty (Space.runs _ _ _ _ _ _ [])

theorem workspace (solve : Solver) (r : Packet n) (m : Mode)
    (w : Controller.Word) (p : Run solve r m w) :
    let u := w.take (10*(n+2))
    w.length + (u.length + (Controller.rewriteBlock (adjacent solve r m) u).length) ≤
      5*(n+1)*(n+2) + 25*(n+2) :=
  Controller.storage (s := (.run n (folded n) (flat n), [])) Space.Fits.empty p

theorem halts_iff (answer : Exact solve) (rep : Represents r D) (m : Mode) :
    (∃ w, Run solve r m w ∧ Controller.halt n w = some true) ↔
      Motion.Success (legal D m) := by
  rw [← decide_iff answer rep]
  constructor
  · rintro ⟨w,reached,halt⟩
    exact Controller.unique (returns solve r m) reached (Controller.halt_iff.mpr rfl) halt
  · intro h
    exact ⟨_,returns solve r m,Controller.halt_iff.mpr (by rw [h])⟩

noncomputable def semantics : Solver := by
  classical
  exact fun _ d b => decide (Feasible d b)

theorem semantics_exact : Exact semantics := by
  classical
  intro n d b
  unfold semantics
  exact decide_eq_true_iff

theorem strict_result (rep : Represents r D) :
    decidePath semantics r .strict = true ↔ Motion.Success D.motion.Strict :=
  decide_iff semantics_exact rep .strict

theorem weak_result (rep : Represents r D) :
    decidePath semantics r .weak = true ↔ Motion.Success D.motion.Weak :=
  decide_iff semantics_exact rep .weak

end Bloom.Search
