import VertexDecision.UniversalBarUpper
import VertexDecision.Bars

noncomputable section
namespace VertexDecision.Universal.Bar
open Flare Node
open Trace.Build (Motion)

variable {F : Type} {D : Board F} {M : F → Motion} {s : ℤ} {k x y : ℝ}
  {w : Install D s} {r : Mark s k} {j : F} {u : Upper D s}

def firstLeg (s : ℤ) : XY := (2000000*s,0)
def lastLeg (s : ℤ) : XY := (0,2000000*s)

structure Pendant (D : Board F) (r : Mark s k) (j : F) where
  cap : F
  separate : cap ≠ j
  foot : (0:XY) ∈ D.corners cap
  first : firstLeg s ∈ D.corners cap
  last : lastLeg s ∈ D.corners cap
  pin : ⟨j,cap,r.tip,0⟩ ∈ D.pins

theorem Pendant.legs (p : Pendant D r j) (w : Install D s) (h : D.rigid M) :
    let d := w.view M j r.tip
    ∃ a b : V2, sq2 a = 1/25 ∧ sq2 b = 1/25 ∧ dot2 a b = 0 ∧
      ∀ z, OpenTriangle d (d+a) (d+b) z → z ∈ interior (convexHull ℝ (w.area M p.cap)) := by
  intro d
  have e : d = w.view M p.cap 0 := congrArg (w.chart M) (h.1.1 _ p.pin)
  let a := w.view M p.cap (firstLeg s) - d
  let b := w.view M p.cap (lastLeg s) - d
  have pos : 0 < (s:ℝ) := by exact_mod_cast w.pos
  have l : sq2 a = 1/25 := by
    unfold a
    rw [e,w.distance]
    simp [firstLeg,units,realPt,sq2,dot2]
    field_simp
    ring
  have t : sq2 b = 1/25 := by
    unfold b
    rw [e,w.distance]
    simp [lastLeg,units,realPt,sq2,dot2]
    field_simp
    ring
  have apart : sq2 (a-b) = 2/25 := by
    unfold a b
    rw [sub_sub_sub_cancel_right,w.distance]
    simp [firstLeg,lastLeg,units,realPt,sq2,dot2]
    field_simp
    ring
  have ortho : dot2 a b = 0 := by
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at l t apart ⊢
    linear_combination (l+t-apart)/2
  have nd : Plane.det a b ≠ 0 := by
    intro bad
    have g := Plane.gram a b
    rw [bad,l,t,ortho] at g
    norm_num at g
  have m : d ∈ w.area M p.cap := e.symm ▸ w.within M p.foot
  have i : d+a ∈ w.area M p.cap := by rw [show d+a = _ from add_sub_cancel _ _]; exact w.within M p.first
  have l' : d+b ∈ w.area M p.cap := by rw [show d+b = _ from add_sub_cancel _ _]; exact w.within M p.last
  refine ⟨a,b,l,t,ortho,fun _ z => OpenTriangle.mem_interior (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ m) (subset_convexHull ℝ _ i) (subset_convexHull ℝ _ l') ?_ z⟩
  simpa using nd

structure Station (w : Install D s) (u : Upper D s) (r : Mark s k) (j : F) where
  rod : Fixed w r j
  pendant : Pendant D r j
  clearRod : ∀ b, j ≠ u.node (arm b 17)
  clearCap : ∀ b, pendant.cap ≠ u.node (arm b 17)

theorem Station.read (g : Station w u r j) (h : D.rigid M)
    (axes : u.Parallel w M (x,100+y)) : Socket.Test x y k := by
  let q : V2 := (x,100+y)
  let l : V2 := (-x,-100-y)
  let d := w.view M j r.tip
  have zero : q+l = 0 := by apply Prod.ext <;> simp [q,l]
  obtain ⟨a,b,ha,hb,ab,inside⟩ := g.pendant.legs w h
  refine ⟨d,a,b,g.rod.length h,ha,hb,ab,?_,?_⟩
  · intro t lo hi
    have i := g.rod.through h lo hi
    obtain ⟨l₁,l₂⟩ := w.exclude h g.rod.fresh i
    refine ⟨l₁,l₂,axes.exclude h g.clearRod ?_⟩
    change q+(l+t • d) ∈ _
    rwa [← add_assoc,zero,zero_add]
  intro z hz
  apply axes.exclude h g.clearCap
  apply inside
  obtain ⟨l₁,l₂,h₁,h₂,h₃,rfl⟩ := hz
  refine ⟨l₁,l₂,h₁,h₂,h₃,?_⟩
  simp only [add_sub_cancel_left]
  rw [← add_assoc,← add_assoc]
  change q+(l+d)+_+_ = _
  rw [← add_assoc,zero,zero_add]

theorem Station.equation (g : Station w u r j) (h : D.rigid M)
    (axes : u.Parallel w M (x,100+y))
    (hx : |x| ≤ 1/10000000) (hy : |y| ≤ 1/10000) (hk : |k| ≤ 1/1000) :
    x^2 + (100+y)^2 = 10000+k^2 :=
  (Socket.test_iff hx hy hk).mp (g.read h axes)

end VertexDecision.Universal.Bar
