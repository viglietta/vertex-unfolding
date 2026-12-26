import VertexDecision.PatchExact
import VertexDecision.LowHull

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation Slice

def lifted (l : Form) (x : V2) := l.atPt (x.1,x.2,0)
def planar (l : Form) := l.c = 0

theorem lifted_xy {l : Form} (h : planar l) (x : V3) : lifted l (xy x) = l.atPt x := by
  unfold planar at h
  simp [lifted,Form.atPt,xy,h]

theorem lifted_flat (l : Form) : Slice.Flat (lifted l) := by
  intro x y a b e
  rw [show b = 1-a by linarith]
  simp [lifted,Form.atPt]
  ring

def onLine (a b : V3) : Form :=
  ⟨a.2.1-b.2.1,b.1-a.1,0,b.2.1*a.1-b.1*a.2.1⟩

theorem line_turn (a b x : V3) :
    (onLine a b).atPt x = Cell.turn (xy a) (xy b) (xy x) := by
  simp [onLine,Form.atPt,Cell.turn,Plane.det,xy]
  ring

@[simp] theorem zero_left (a b : V3) : (onLine a b).atPt a = 0 := by
  simp [line_turn,Cell.turn,Plane.det]

@[simp] theorem zero_right (a b : V3) : (onLine a b).atPt b = 0 := by
  simp [line_turn,Cell.turn,Plane.det,mul_comm]

theorem interpolate (a b c : V3) (tri : Cell.turn (xy a) (xy b) (xy c) ≠ 0) (u v w : ℝ) :
    ∃ l : Form, planar l ∧ l.atPt a = u ∧ l.atPt b = v ∧ l.atPt c = w := by
  let d := Cell.turn (xy a) (xy b) (xy c)
  have eqA : (onLine b c).atPt a = d := (line_turn _ _ _).trans (Cell.rotate _ _ _).symm
  have eqB : (onLine c a).atPt b = d := (line_turn _ _ _).trans (Cell.rotate _ _ _)
  have eqC : (onLine a b).atPt c = d := line_turn _ _ _
  let times (l : Form) (i : ℝ) : Form := ⟨i*l.a,i*l.b,i*l.c,i*l.d⟩
  have eval (l : Form) (i : ℝ) (x : V3) :
      (times l i).atPt x = i*l.atPt x := by simp [times,Form.atPt]; ring
  refine ⟨total (times (ratio (onLine b c) d) u) (times (ratio (onLine c a) d) v)
    (times (ratio (onLine a b) d) w) 0,?_,?_,?_,?_⟩
  · simp [planar,total,times,ratio,onLine]
  all_goals simp [eval,eqA,eqB,eqC,show d ≠ 0 from tri]

variable {I : Type} (v : I → V3)

def flatPlan (i : I) := xy (v i)

structure Tile (P : Set I) (s : V3 → Prop) : Prop where
  triangle : ∃ a b c, P = {a,b,c} ∧
    Cell.turn (flatPlan v a) (flatPlan v b) (flatPlan v c) ≠ 0
  within : ∀ x, s x → xy x ∈ convexHull ℝ (flatPlan v '' P)
  internal : ∀ l : Form, planar l → (∀ i ∈ P, 0 ≤ l.atPt (v i)) →
    (∃ i ∈ P, 0 < l.atPt (v i)) → ∀ x, s x →
      0 ≤ l.atPt x ∧ (l.atPt x = 0 → ∃ i ∈ P, v i = x)
  facet : ∃ l : Form, (∀ x, s x → l.atPt x = 0) ∧
    ∀ i ∈ P, 0 ≤ l.atPt (v i) ∧ (l.atPt (v i) = 0 → s (v i))

namespace Tile
open scoped Classical
variable {v} {P Q : Set I} {s t : V3 → Prop}

theorem project (h : Tile v P s) {x : V3} (hx : Hull s x) :
    xy x ∈ convexHull ℝ (flatPlan v '' P) := by
  induction hx with
  | vertex a => exact h.within _ a
  | between d hd he _ _ i j =>
    exact convex_convexHull ℝ _ i j (sub_nonneg.mpr he.le) hd.le (by ring)

theorem mask (h : Tile v P s) (Q : Set I) :
    ∃ l : Form, planar l ∧ ∀ i ∈ P, l.atPt (v i) = if i ∈ Q then 0 else 1 := by
  classical
  obtain ⟨a,b,c,rfl,tri⟩ := h.triangle
  let f (i : I) : ℝ := if i ∈ Q then 0 else 1
  obtain ⟨l,p,u,w,e⟩ := interpolate (v a) (v b) (v c) tri (f a) (f b) (f c)
  refine ⟨l,p,?_⟩
  intro i hi
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
  rcases hi with rfl|rfl|rfl
  · exact u
  · exact w
  · exact e

theorem restrict (h : Tile v P s) (ne : ¬P ⊆ Q)
    {x : V3} (hx : Hull s x) (whereAt : xy x ∈ convexHull ℝ (flatPlan v '' (P ∩ Q))) :
    Hull (fun y => s y ∧ ∃ i ∈ Q, v i = y) x := by
  classical
  obtain ⟨l,p,e⟩ := h.mask Q
  have nonneg (i) (hi : i ∈ P) : 0 ≤ l.atPt (v i) := by
    rw [e i hi]
    split <;> simp
  obtain ⟨j,hj,nj⟩ := Set.not_subset.mp ne
  have strict : 0 < l.atPt (v j) := by rw [e j hj,ite_eq_right nj]; norm_num
  have k := h.internal l p nonneg ⟨_,hj,strict⟩
  have bound : 0 ≤ -lifted l (xy x) := by
    apply (Slice.high _ (Slice.neg (lifted_flat l)) _ Set.univ _ whereAt).1
    rintro _ ⟨i,⟨a,b⟩,rfl⟩
    refine ⟨?_,fun _ => Set.mem_univ _⟩
    unfold flatPlan
    rw [lifted_xy p,e i a,ite_eq_left b]
    simp
  rw [lifted_xy p] at bound
  have keep (y) (hy : s y) : 0 ≤ l.atPt y ∧
      (l.atPt y = 0 → s y ∧ ∃ i ∈ Q, v i = y) := by
    refine ⟨(k _ hy).1,fun e' => ⟨hy,?_⟩⟩
    obtain ⟨i,m,rfl⟩ := (k _ hy).2 e'
    exact ⟨i,by by_contra ng; rw [e i m,ite_eq_right ng] at e'; exact one_ne_zero e',rfl⟩
  have hyp := Hull.high (q := fun y => s y ∧ ∃ i ∈ Q, v i = y) l keep hx
  exact hyp.2 (le_antisymm (neg_nonneg.mp bound) hyp.1)

theorem proper (h : Tile v P s) (g : Tile v Q t) (ne : ¬P ⊆ Q)
    (meet : Meet (flatPlan v) P Q) {x : V3} (a : Hull s x) (b : Hull t x) :
    Hull (fun y => s y ∧ t y) x := by
  have k := h.restrict ne a (meet _ (h.project a) (g.project b))
  obtain ⟨l,zp,vp⟩ := g.facet
  have e : Separated (fun y => s y ∧ ∃ i ∈ Q, v i = y) t := by
    refine ⟨l,?_,fun y ht => (zp y ht).le⟩
    rintro _ ⟨_,i,m,rfl⟩
    exact vp i m
  exact common_hull e (fun _ e c => ⟨e.1,c⟩) k b

theorem basic (a b c : I) (tri : Cell.turn (flatPlan v a) (flatPlan v b) (flatPlan v c) ≠ 0) :
    Tile v {a,b,c} (fun x => ∃ i ∈ ({a,b,c} : Set I), v i = x) := by
  refine ⟨⟨a,b,c,rfl,tri⟩,?_,?_,?_⟩
  · rintro _ ⟨i,m,rfl⟩
    exact subset_convexHull _ _ ⟨_,m,rfl⟩
  · rintro l _ h _ _ ⟨i,m,rfl⟩
    exact ⟨h i m,fun _ => ⟨i,m,rfl⟩⟩
  · refine ⟨⟨0,0,0,0⟩,fun x _ => by simp [Form.atPt],?_⟩
    exact fun i m => ⟨by simp [Form.atPt],fun _ => ⟨i,m,rfl⟩⟩

end Tile
end VertexDecision.Cap.Patch
