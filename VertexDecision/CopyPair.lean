import VertexDecision.EdgeOrientation

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Plane Separation DiskSection Branches
open scoped Classical

def Nearly (ε : ℝ) (p q : V3) : Prop :=
  dot3 p q < 0 ∧ sq3 p * sq3 q < (1+ε^2)*(dot3 p q)^2

def vector (v : Socket → V3) (e : Arrow) := v e.2 - v e.1

def touches (e : Arrow) (a : Socket) := a = e.1 ∨ a = e.2

instance (e : Arrow) (a : Socket) : Decidable (touches e a) := by
  unfold touches
  infer_instance

def normal (z : Socket → V2) (r : ℝ) (e : Arrow) := r • Cell.right (z e.1) (z e.2)

variable {v : Socket → V3} {g : V3 → V2} {m : Row} {r ε : ℝ} {e l : Arrow}

theorem point_mem (v : Socket → V3) {x : Socket} (h : x ∈ cycle m) : cells v m (v x) :=
  ⟨x,h,rfl⟩

theorem cells_finite (v : Socket → V3) (m : Row) : FiniteFace (cells v m) := by
  apply (Set.finite_range v).subset
  rintro _ ⟨i,_,rfl⟩
  exact ⟨i,rfl⟩

theorem first_mem (d : e ∈ darts (cycle m)) : e.1 ∈ cycle m ∧ e.2 ∈ cycle m :=
  (local_counts (show step m e.1 e.2 from .inl d)).2.1

theorem touches_mem {a : Socket} (d : e ∈ darts (cycle m)) (t : touches e a) : a ∈ cycle m := by
  rcases t with rfl|rfl
  · exact (first_mem d).1
  exact (first_mem d).2

theorem AlongCycle.holds (z : AlongCycle (g ∘ v) m r)
    (d : e ∈ darts (cycle m)) {a : Socket} (t : touches e a)
    (nz : normal (g ∘ v) r e ≠ 0) :
    Cell.Support (g '' {x | cells v m x}) (g (v a)) (normal (g ∘ v) r e) := by
  let n := normal (g ∘ v) r e
  have eq (i) : dot2 n (g (v e.1)) - dot2 n (g (v i)) =
      r*Cell.turn (g (v e.1)) (g (v e.2)) (g (v i)) := by
    rw [← Cell.right_score]
    simp [n,normal,dot2]
    ring
  have atEnd (i) (h : touches e i) : dot2 n (g (v i)) = dot2 n (g (v e.1)) := by
    rcases h with rfl|rfl
    · rfl
    exact (sub_eq_zero.mp (by simpa [Cell.turn,det,mul_comm] using eq e.2)).symm
  refine ⟨Set.mem_image_of_mem _ (point_mem v (touches_mem d t)),nz,?_⟩
  rintro _ ⟨_,⟨i,j,rfl⟩,rfl⟩
  change dot2 n _ ≤ dot2 n _
  rw [atEnd _ t]
  by_cases h : touches e i
  · exact (atEnd _ h).le
  rw [touches,not_or] at h
  exact (sub_nonneg.mp ((eq i).symm ▸ (z e d i j h.1 h.2).le))

theorem normal_dot (u : Isometric (cells v m) g) (s : r = 1 ∨ r = -1)
    (a : e ∈ darts (cycle m)) (b : l ∈ darts (cycle m)) :
    dot2 (normal (g ∘ v) r e) (normal (g ∘ v) r l) = dot3 (vector v e) (vector v l) := by
  obtain ⟨p,q⟩ := first_mem a
  obtain ⟨x,y⟩ := first_mem b
  unfold vector
  rw [← u.dots (point_mem v p) (point_mem v q) (point_mem v x) (point_mem v y)]
  rcases s with rfl|rfl <;> simp [dot2,normal,Cell.right] <;> ring

theorem Certified.copy (f : Certified v) (p : 0 < ε)
    (a : e ∈ darts (cycle m)) (b : l ∈ darts (cycle m))
    {x y : Socket} (s : touches e x) (t : touches l y)
    (k : Nearly ε (vector v e) (vector v l)) :
    CopyAt ε (cells v m) (v x) (v y) := by
  have hx := point_mem v (touches_mem a s)
  have hy := point_mem v (touches_mem b t)
  obtain ⟨g,u⟩ := Isometric.exists_of_flat (f.flat m) hx
  obtain ⟨r,w,z⟩ := f.oriented u
  let n := normal (g ∘ v) r e
  let j := normal (g ∘ v) r l
  have neg : dot2 n j < 0 := by rw [normal_dot u w a b]; exact k.1
  have nz : n ≠ 0 := by intro e;simp [e,dot2] at neg
  have jz : j ≠ 0 := by intro e;simp [e,dot2] at neg
  refine ⟨cells_finite _ _,hx,hy,g,u.dist,n,j,z.holds a s nz,z.holds b t jz,neg,?_⟩
  have e₁ : sq2 n = sq3 (vector v e) := normal_dot u w a a
  have e₂ : sq2 j = sq3 (vector v l) := normal_dot u w b b
  have bnd : sq2 n * sq2 j < (1+ε^2)*(dot2 n j)^2 := by
    rw [e₁,e₂,normal_dot u w a b]
    exact k.2
  have eq : (det n j)^2 = sq2 n*sq2 j - (dot2 n j)^2 := by simp [sq2,dot2,det];ring
  have pos := mul_pos p (neg_pos.mpr neg)
  have h : |det n j|^2 < (ε * -dot2 n j)^2 := by
    rw [sq_abs,eq]
    linarith only [bnd]
  exact (lt_of_pow_lt_pow_left₀ 2 pos.le h).le

theorem exact_copy {S : V3 → Prop} {x y : V3} (fin : FiniteFace S) (flat : FlatFace {z | S z})
    (hx : S x) (hy : S y) (k : Form) (strict : k.atPt x < k.atPt y)
    (bounds : ∀ z, S z → k.atPt x ≤ k.atPt z ∧ k.atPt z ≤ k.atPt y)
    (p : 0 ≤ ε) : CopyAt ε S x y := by
  obtain ⟨g,u⟩ := Isometric.exists_of_flat flat hx
  obtain ⟨n,e,v⟩ := u.forms k
  have a := v _ hx
  have b := v _ hy
  have nz : n ≠ 0 := by
    rintro rfl
    simp [a,b,dot2] at strict
  refine ⟨fin,hx,hy,g,u.dist,Cell.Opposite.almost ⟨n,?_,?_⟩ p⟩
  · refine ⟨Set.mem_image_of_mem _ hx,nz,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    linarith only [a,v i hi,(bounds i hi).1]
  refine ⟨Set.mem_image_of_mem _ hy,neg_ne_zero.mpr nz,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  have z : dot2 n (g y) ≤ dot2 n (g i) := by linarith only [b,v i hi,(bounds i hi).2]
  simp only [dot2,Prod.fst_neg,Prod.snd_neg,neg_mul] at z ⊢
  linarith only [z]

end VertexDecision.Cap.Patch
