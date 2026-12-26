import VertexDecision.UniversalShort

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build Lock Lock.Plate
open Slide (Split)

variable {F : Type} {D : Board F} {M : F → Motion} {d s : ℝ}
    {i j a b : F} {x y z p q r t u v : V2}

structure On (D : Board F) (d : ℝ) (a i : F) (x y z : V2) : Prop where
  joint : D.joined i a
  first : D.mark d i x
  second : D.mark d i y
  third : D.mark d i z
  area : Plane.det (y-x) (z-x) ≠ 0

theorem On.read (k : On D d a i x y z) (h : Study D d M) (c : V2) :
    let A := sample D d M i c
    (M a).go x - c ∈ A ∧ (M a).go y - c ∈ A ∧ (M a).go z - c ∈ A ∧
    (interior (convexHull ℝ A)).Nonempty := by
  have l := h.read k.joint c k.first
  have m := h.read k.joint c k.second
  have n := h.read k.joint c k.third
  refine ⟨l,m,n,volume l m n ?_⟩
  convert mul_ne_zero (gram_det (M a).basis) k.area using 1
  simp [Motion.go,world,place,Plane.det]
  ring

def Probe (D : Board F) (d : ℝ) (a b : F) (p q u v : V2) : Prop :=
  ∃ i j x y, i ≠ j ∧ On D d a i (p-(1/10:ℝ) • u) (p+(1/10:ℝ) • u) (p-(2:ℝ) • v) ∧
    On D d b j x y (q+(2:ℝ) • v) ∧ q = (1/2:ℝ) • x + (1/2:ℝ) • y

theorem Probe.read (k : Probe D d a b p q u v) (h : Study D d M)
    (f : VertexDecision.Array.Parallel (M a).go) (c : V2)
    (extra : VertexDecision.Array.Parallel (M b).go ∨
      central ((M a).go p - c) ((M b).go q - c) u v) :
    Slide.Front ((M a).go p - c) u v ((M b).go q - c) := by
  obtain ⟨i,j,x,y,ne,A,B,mid⟩ := k
  obtain ⟨l,r,w,t⟩ := A.read h c
  obtain ⟨g,m,b₀,e⟩ := B.read h c
  have ga (x : V2) : (M a).go (p-x) - c = (M a).go p - c - x := by rw [f,f]; abel
  have gb (x : V2) : (M a).go (p+x) - c = (M a).go p - c + x := by rw [f,f]; abel
  rw [ga] at l w
  rw [gb] at r
  have sep := split (h.separate ne c) t e
  apply short_test sep (subset_convexHull ℝ _ l) (subset_convexHull ℝ _ r)
    (subset_convexHull ℝ _ w)
  · convert sep.right (subset_convexHull ℝ _ g) (subset_convexHull ℝ _ m)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    rw [mid]
    apply Prod.ext <;> simp [Motion.go,world,place] <;> ring
  · intro zero
    apply A.area
    simp [Plane.det] at zero ⊢
    linear_combination -2/5 * zero
  rcases extra with par | close
  · left
    convert subset_convexHull ℝ _ b₀ using 1
    rw [par,par]
    abel
  exact Or.inr close

theorem Probe.parallel (k : Probe D d a b p q u v) (h : Study D d M)
    (f : VertexDecision.Array.Parallel (M a).go) (g : VertexDecision.Array.Parallel (M b).go) :
    Slide.Front p u v (q + ((M b).shift - (M a).shift)) := by
  have e := k.read h f (M a).shift (.inl g)
  rw [f,g,VertexDecision.Array.shift,VertexDecision.Array.shift,Motion.go_zero,
    Motion.go_zero,add_sub_cancel_right,add_sub_assoc] at e
  exact e

def Gauge (D : Board F) (d : ℝ) (a b : F) (u v : V2) :=
  ∃ p q, Probe D d a b p p u v ∧ Probe D d a b q q u (-v)

theorem Gauge.read (k : Gauge D d a b u v) (h : Study D d M)
    (f : VertexDecision.Array.Parallel (M a).go) (g : VertexDecision.Array.Parallel (M b).go) :
    VertexDecision.Array.Tie u v (M a).shift (M b).shift := by
  obtain ⟨p,q,r,w⟩ := k
  exact ⟨p,q,r.parallel h f g,w.parallel h f g⟩

end VertexDecision.Universal
