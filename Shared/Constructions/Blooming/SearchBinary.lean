import Blooming.SearchInput

namespace Bloom.Search.Binary
open SingleCut Bridge
variable {n : Nat}

def localEquations (a : Raw n) (s : Pose n) (i : Fin n) (b l : Bool) (j : Fin n) :=
  cayleyBlock (unitForm j.succ) (unitForm (a.parent j)) (setting s i b j)
    (minus (localPt b l j.succ) (pin j))
    (minus (localPt b l (a.parent j)) (pin j))

def formulas (a : Raw n) (m : Mode) (s : Pose n) (i : Fin n) :=
  (List.finRange (n+1)).flatMap fun f => (List.finRange (n+1)).map fun g =>
    interval n ++ every normalize ++
      both (fun b => both (fun l => every (localEquations a s i b l))) ++ reading m f g

theorem formulas_extract (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) :
    formulas (extract r) m s i = query r.tree m s i := rfl

def edge (solver : Word → Bool) (m : Mode) (a : Raw n) (s z : Pose n) : Bool :=
  (List.finRange n).any fun i =>
    decide (z = toggle s i) && !(formulas a m s i).any (fun b => solver (question a.data b))

theorem edge_extract (solver : Word → Bool) (m : Mode) (r : Packet n) :
    edge solver m (extract r) = adjacent (ask solver) r m := by
  funext s z
  simp only [edge,formulas_extract,data_extract]
  rfl

def run (solver : Word → Bool) (m : Mode) (w : Word) :=
  let a := parse w
  Space.path (edge solver m a.2) (Masks.decode a.1) a.1 (folded a.1) (flat a.1)

def start (w : Word) := initial (parse w).1
def tick (solver : Word → Bool) (m : Mode) (w : Word) :=
  Controller.step (edge solver m (parse w).2)
def output (w : Word) := Controller.halt (parse w).1
def Trace (solver : Word → Bool) (m : Mode) (w : Word) :=
  Reach (fun x y => tick solver m w x = y) (start w)

theorem runs (solver : Word → Bool) (m : Mode) (w : Word) :
    ∃ z, Trace solver m w z ∧ output w z = some (run solver m w) := by
  let k := (parse w).1
  let e := edge solver m (parse w).2
  exact ⟨_,Controller.forward Space.Fits.empty
    (Space.runs e (Masks.decode k) k k (folded k) (flat k) []),
    Controller.halt_iff.mpr rfl⟩

theorem storage (solver : Word → Bool) (m : Mode) (w z : Word) (h : Trace solver m w z) :
    footprint z (parse w).1 (edge solver m (parse w).2) ≤ controlLimit w.length := by
  let k := (parse w).1
  have small : k ≤ w.length := Nat.min_le_right _ _
  apply Nat.le_trans (Controller.storage (m:=k) (s := (.run k (folded k) (flat k), []))
    (e:=edge solver m (parse w).2) Space.Fits.empty h)
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.add_le_add_right small 1))
      (Nat.add_le_add_right small 2)) (Nat.mul_le_mul_left 25 (Nat.add_le_add_right small 2))

theorem run_iff {solver : Word → Bool} (exactness : ∀ w, solver w = true ↔ Language w)
    (m : Mode) (d : Target.Drawing n) : run solver m d.word = true ↔ Target.Wins d m := by
  rw [run,parse_ok]
  simp only [edge_extract]
  exact decide_iff (ask_exact exactness) d.correct m

theorem output_iff {solver : Word → Bool} (exactness : ∀ w, solver w = true ↔ Language w)
    (m : Mode) (d : Target.Drawing n) :
    (∃ z, Trace solver m d.word z ∧ output d.word z = some true) ↔ Target.Wins d m := by
  rw [←run_iff exactness]
  obtain ⟨x,hx,r⟩ := runs solver m d.word
  constructor
  · rintro ⟨z,hz,h⟩
    exact Controller.unique (e:=edge solver m (parse d.word).2) hx hz r h
  · intro yes
    exact ⟨x,hx,yes ▸ r⟩

end Bloom.Search.Binary
