import Bloom.Motion
import Bridge.SourceHardness

namespace Bloom.MachineGraph
open Complexity SAT ThreeSAT Bridge Bridge.Sim
variable {n : Nat}
abbrev Node (n : Nat) := Fin (n+2) → Bool
def tagS (n : Nat) : Fin (n+2) := ⟨0,by omega⟩
def tagT (n : Nat) : Fin (n+2) := ⟨1,by omega⟩
def start (n : Nat) : Node n := fun j => j == tagS n
def stop (n : Nat) : Node n := fun j => j == tagT n
def row (n : Nat) (a : Assignment) : Node n :=
  fun j => if j.val < 2 then false else a (j.val-2)
def plain (x : Node n) := x (tagS n) = false ∧ x (tagT n) = false
def unpack (x : Node n) (i : Nat) := if h : i < n then x ⟨i+2,by omega⟩ else false
def pair (x y : Node n) (i : Nat) :=
  if i < n then unpack x i else unpack y (i-n)

@[simp] theorem row_plain (a : Assignment) : plain (row n a) := by
  simp [plain,row,tagS,tagT]

theorem unpack_row (a : Assignment) : AgreesBelow n (unpack (row n a)) a := by
  intro i hi
  simp [unpack,hi,row]

def Valid (x : Node n) := x = start n ∨ x = stop n ∨ plain x
def Edge (I F : CNF) (x y : Node n) :=
  (x = start n ∧ plain y ∧ evalCNF (unpack y) I = true) ∨
  (plain x ∧ plain y ∧ evalCNF (pair x y) F = true) ∨
  (plain x ∧ y = stop n ∧ unpack x 1 = true)
def Adj (I F : CNF) (x y : Node n) :=
  (x = y ∧ Valid x) ∨ Edge I F x y ∨ Edge I F y x

variable {I F : CNF} {x y : Node n}
theorem symm (e : Adj I F x y) : Adj I F y x := by
  rcases e with ⟨rfl,h⟩|e|e
  · exact .inl ⟨rfl,h⟩
  · exact .inr (.inr e)
  · exact .inr (.inl e)

theorem valid (e : Adj I F x y) : Valid x := by
  rcases e with ⟨_,v⟩|e|e
  · exact v
  · rcases e with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩ <;> simp [Valid,a]
  · rcases e with ⟨_,a,_⟩|⟨_,a,_⟩|⟨_,a,_⟩ <;> simp [Valid,a]

theorem uniqueS (e : Adj I F x y) (h : x (tagS n) = true) : x = start n := by
  rcases valid e with a|rfl|a
  · exact a
  · simp [stop,tagS,tagT] at h
  · exact False.elim (Bool.false_ne_true (a.1.symm.trans h))

theorem uniqueT (e : Adj I F x y) (h : y (tagT n) = true) : y = stop n := by
  rcases valid (symm e) with rfl|a|a
  · simp [start,tagS,tagT] at h
  · exact a
  · exact False.elim (Bool.false_ne_true (a.2.symm.trans h))

variable {P : Prop} {E : Assignment → Prop}
def basin (P : Prop) (E : Assignment → Prop) (x : Node n) :=
  if x (tagS n) then P else if x (tagT n) then True else E (unpack x)

theorem ordinary (h : plain x) : basin P E x ↔ E (unpack x) := by
  simp [basin,h.1,h.2]

theorem preserve (R : TwoRows.Reading n I F E P) (e : Edge I F x y) :
    basin P E x ↔ basin P E y := by
  rcases e with ⟨rfl,v,h⟩|⟨u,v,h⟩|⟨u,rfl,h⟩
  · rw [ordinary v,R.init _ h]; simp [basin,start]
  · rw [ordinary u,ordinary v]
    refine Iff.trans (R.ext _ (pair x y) ?_) (Iff.trans (R.step _ h) (R.ext _ _ ?_))
    · intro i hi; simp [pair,hi]
    · intro i _; simp [pair,show ¬ n+i < n by omega]
  · rw [ordinary u]
    simp [R.yes _ h,basin,stop,tagS,tagT]

theorem sound (R : TwoRows.Reading n I F E P)
    (p : Walk (Adj I F) (start n) (stop n)) : P := by
  have eq := transport (@basin n P E) (R := Adj I F) (by
    intro a b e
    rcases e with ⟨rfl,_⟩|e|e
    · exact Iff.rfl
    · exact preserve R e
    · exact (preserve R e).symm) p
  simpa [basin,start,stop,tagS,tagT] using eq

theorem run (M : Machine) (c k : Nat) (w : Complexity.Word)
    (fit : TapeSpace.Fits M (powerBound c k)) :
    let m := size M (width c k w)
    Walk (Adj (initFormula M c k w) (formula M c k w)) (start m) (stop m) ↔ Accepts M w := by
  intro m
  let C := initFormula M c k w
  let D := formula M c k w
  let f := rowAt M (width c k w) w
  have R : TwoRows.Reading m C D (eventual M (width c k w)) (Accepts M w) :=
    ⟨eventual_ext M _,fun x => init_iff M c k w x fit,step_iff M c k w,bit_eventual M _⟩
  constructor
  · exact sound R
  intro yes
  obtain ⟨t,hit⟩ := row_accepts M c k w fit yes
  have tail (i : Nat) (exit : f i 1 = true) :
      Walk (Adj C D) (row m (f 0)) (stop m) := by
    have last : Walk (Adj C D) (row m (f i)) (stop m) := by
      refine .step (.inr (.inl (.inr (.inr ⟨row_plain _,rfl,?_⟩)))) (.stay _)
      exact (unpack_row (n:=m) (f i) 1 (one_lt_size M _)).trans exit
    clear exit
    induction i with
    | zero => exact last
    | succ i ih =>
      apply ih
      refine .step (.inr (.inl (.inr (.inl ⟨row_plain _,row_plain _,?_⟩)))) last
      apply step_sat M c k w i
      · intro j hj
        have u : j < m := hj
        simp [pair,u]
        exact unpack_row _ _ u
      · intro j hj
        change pair _ _ (m+j) = _
        simp only [pair, Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false,Nat.add_sub_cancel_left]
        exact unpack_row _ _ hj
  refine Walk.step (.inr (.inl (.inl ⟨rfl,row_plain _,?_⟩))) (tail t hit)
  exact (evalCNF_agrees (init_bound M c k w) (unpack_row _)).trans (init_sat M c k w)

end Bloom.MachineGraph
