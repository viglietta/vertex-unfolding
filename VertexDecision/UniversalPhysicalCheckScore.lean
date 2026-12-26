import VertexDecision.UniversalPhysicalCheckStock

noncomputable section
namespace VertexDecision.Universal.PhysicalCheck
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit)
open Ten Ten.Contact Ten.End
open Ten.World (Pose)
open PhysicalHinge (cycle occurs ten shift shift_view Direct shift_direct)
open UniversalWrite (Spread)

variable {d δ s j k ε : ℝ} {p q v w : V2} {u : ℤ} {z : Slot} {i : Fin 8}
    {t : Build.Test} {m n : ℕ} {Q : Fin m → Equation (Fin n)}

variable {A B : Set V2}

structure Separation (A B : Set V2) (n : V2) (g : ℝ) : Prop where
  least : ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ B, g ≤ dot2 n (y-x)
  attained : ∃ x ∈ convexHull ℝ A, ∃ y ∈ convexHull ℝ B, g = dot2 n (y-x)

theorem Separation.clear (h : Separation A B p s) (e : 0 < s) :
    Disjoint (convexHull ℝ A) (convexHull ℝ B) := by
  apply Set.disjoint_left.mpr
  intro x a b
  have k := e.trans_le (h.least x a x b)
  simp [dot2] at k

theorem normals (a : Slide.Axes v w) (j : ℝ) :
    dot2 (w-j • v) v = -j ∧ dot2 (w-j • v) w = 1 := by
  obtain ⟨x,y,h⟩ := a
  simp [dot2,sq2] at x y h ⊢
  constructor
  · linear_combination h-j*x
  linear_combination y-j*h

theorem score (a : Range d δ) (ax : Slide.Axes v w) (e : |j| ≤ 1) (f : |k| ≤ 2*δ^2)
    (p q : V2) :
    Separation (compareAt d δ j 0 p v w) (compareAt d δ j k q (-v) (-w))
      (w-j • v) (dot2 (w-j • v) (q-p)) := by
  obtain ⟨u,r⟩ := normals ax j
  have sm : |(0:ℝ)| ≤ 2*δ^2 := by simp; positivity
  have g := comparison_bound a e sm p u r
  have h := comparison_bound (n:=-(w-j • v)) (u:=-v) (v:=-w) a e f q
    (by simp [dot2] at u ⊢; linarith only [u]) (by simp [dot2] at r ⊢; linarith only [r])
  refine ⟨?_,p,(compare_pts a _ sm ax p).2.2.1,q,
    (compare_pts a _ f (Lock.Plate.axes_neg ax) q).2.2.1,rfl⟩
  intro x hx y hy
  have l := UniversalWrite.hull_bound g hx
  have t := UniversalWrite.hull_bound h hy
  simp [dot2] at l t ⊢
  linarith only [l,t]

theorem moved (d δ j k : ℝ) (p v w r : V2) :
    (shift r).view '' compareAt d δ j k p v w = compareAt d δ j k (p+r) v w := by
  rw [compareAt,compareAt,Set.image_image]
  apply Set.image_congr
  intro z _
  rw [shift_view,Contact.centered,Contact.centered,Lock.Plate.world,Lock.Plate.world]
  abel

theorem add_gap (ax : Slide.Axes v w) (j : ℝ) (p q : V2) (ε : ℝ) :
    dot2 (w-j • v) ((q+ε • w)-p) = dot2 (w-j • v) (q-p)+ε := by
  have u := (normals ax j).2
  simp [dot2] at u ⊢
  linear_combination ε*u

end VertexDecision.Universal.PhysicalCheck
