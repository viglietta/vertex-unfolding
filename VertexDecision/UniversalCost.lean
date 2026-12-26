import VertexDecision.UniversalBoard

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build ETR RealSystem
open scoped Classical

variable {F G A : Type} {l : ℕ}

def Admissible (l : ℕ) (t : Formula A) := Circuit.Weak t ∧ Circuit.bits l t

theorem all_ok {xs : List G} {f : G → Formula A}
    (h : ∀ i ∈ xs, Admissible l (f i)) : Admissible l (allOf xs f) := by
  induction xs with
  | nil => exact ⟨trivial,trivial⟩
  | cons a xs ih =>
    have p := h a (by simp)
    have q := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    exact ⟨⟨p.1,q.1⟩,⟨p.2,q.2⟩⟩

def Short (l : ℕ) (p : XY) := |p.1| < (2:ℤ)^l ∧ |p.2| < (2:ℤ)^l

structure Board.Small (D : Board F) (l : ℕ) : Prop where
  pos : 0 < l
  points : ∀ i, ∀ p ∈ D.corners i, Short l p
  anchors : ∀ p ∈ D.pins, Short l p.left ∧ Short l p.right

theorem cmp_ok {i j : F} {a b : List XY} (s : Bool) (n : Key F)
    (u : ∀ p ∈ a, Short l p) (v : ∀ p ∈ b, Short l p) :
    Admissible l (compareAll n i j a b s) := by
  apply all_ok
  intro p hp
  apply all_ok
  intro q hq
  have h (k : F) (r : XY) (w : Short l r) : (score n k r).bounded l := by
    simp only [score,proj,Term.bounded,w.1,w.2,and_self]
  cases s <;> exact ⟨trivial,h i p (u p hp),h j q (v q hq)⟩

theorem Board.Small.ok {D : Board F} (h : D.Small l) (fs : List F) :
    Admissible l (D.formula fs) := by
  have one : |(1:ℤ)| < 2^l := by
    rw [abs_one]
    exact one_lt_pow₀ (by decide) h.pos.ne'
  have zero : |(0:ℤ)| < 2^l := by rw [abs_zero]; positivity
  have a : Admissible l (allOf fs axes) := by
    apply all_ok
    intro i _
    simp only [Admissible,axes,Circuit.Weak,Circuit.bits,product,Term.bounded,one,zero,and_self]
  have b : Admissible l (allOf D.pins fixed) := by
    apply all_ok
    intro p hp
    obtain ⟨⟨u,v⟩,w,g⟩ := h.anchors p hp
    simp only [Admissible,fixed,Circuit.Weak,Circuit.bits,proj,Term.bounded,u,v,w,g,and_self]
  unfold Board.formula
  suffices a' : Admissible l (allOf fs fun i => allOf fs fun j =>
      if i = j then .const true else apart i j (D.corners i) (D.corners j)) from
    ⟨⟨a.1,b.1,a'.1⟩,a.2,b.2,a'.2⟩
  apply all_ok
  intro i _
  apply all_ok
  intro j _
  split
  · exact ⟨trivial,trivial⟩
  have uv (f g : F) (s : Bool) :=
    cmp_ok (i:=f) (j:=g) s (normal i j) (h.points f) (h.points g)
  exact ⟨⟨trivial,(uv i i true).1,(uv j j true).1,(uv i j false).1⟩,
    ⟨⟨⟨trivial,trivial⟩,trivial,trivial⟩,one⟩,
    (uv i i true).2,(uv j j true).2,(uv i j false).2⟩

def pairCost (k : ℕ) := (48*k+2)*k+1

theorem compare_size (n : Key F) (i j : F) (s : Bool) {a b : List XY}
    {k : ℕ} (u : a.length ≤ k) (v : b.length ≤ k) :
    (compareAll n i j a b s).size ≤ pairCost k := by
  unfold compareAll
  refine (size_all _ _ (48*k+1) ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ u) _)
  intro p
  refine (size_all _ _ 47 ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ v) _)
  intro q
  cases s <;> change 47 ≤ 47 <;> decide

def cost (n k p : ℕ) := (40*n+1)+((40*p+1)+(((3*pairCost k+14)*n+2)*n+1)+1)+1

theorem Board.size (D : Board F) (fs : List F) {k : ℕ}
    (h : ∀ i, (D.corners i).length ≤ k) :
    (D.formula fs).size ≤ cost fs.length k D.pins.length := by
  have a := size_all fs axes 39 (fun i => by change 29 ≤ 39; decide)
  have b := size_all D.pins fixed 39 (fun p => by change 39 ≤ 39; decide)
  unfold formula cost
  simp only [Formula.size]
  refine Nat.add_le_add_right (Nat.add_le_add a (Nat.add_le_add_right (Nat.add_le_add b ?_) _)) _
  apply size_all _ _ ((3*pairCost k+14)*fs.length+1)
  intro i
  apply size_all _ _ (3*pairCost k+13)
  intro j
  split
  · rw [Formula.size]; omega
  simp only [apart,Formula.size,Term.size,product]
  have w (f g : F) (s : Bool) :=
    compare_size (normal i j) f g s (h f) (h g)
  have e := w i i true
  have f := w j j true
  have g := w i j false
  omega

end VertexDecision.Universal
