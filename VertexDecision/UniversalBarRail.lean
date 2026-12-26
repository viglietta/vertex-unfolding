import VertexDecision.UniversalBarView
import VertexDecision.Jaw

noncomputable section
namespace VertexDecision.Universal.Bar
open Flare Node
open Trace.Build (Motion)
open Lock.Plate (volume hull_three)

structure Horizontal (i : Node) (a b : ℤ) : Prop where
  ordered : a < b
  start : (a,-80000000) ∈ keep i
  finish : (b,-80000000) ∈ keep i
  width : ∃ p ∈ keep i, p.2 ≠ -80000000

theorem cover {x : ℝ} (hx : |x| ≤ 4) :
    ∃ i a b, Horizontal i a b ∧ ↑a/10000000 ≤ x ∧ x ≤ ↑b/10000000 := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  by_cases p : x ≤ -25/8
  · exact ⟨arm true 3,-48750000,-31250000,
      ⟨by decide,by decide,by decide,(-42000000,-82000000),by decide,by decide⟩,
      by norm_num; linarith,by norm_num; linarith⟩
  by_cases q : x ≤ -23/8
  · exact ⟨arm true 2,-31250000,-28750000,
      ⟨by decide,by decide,by decide,(-30750000,-80500000),by decide,by decide⟩,
      by norm_num; linarith,by norm_num; linarith⟩
  by_cases r : x ≤ -9/8
  · exact ⟨arm true 1,-28750000,-11250000,
      ⟨by decide,by decide,by decide,(-22000000,-82000000),by decide,by decide⟩,
      by norm_num; linarith,by norm_num; linarith⟩
  by_cases t : x ≤ -7/8
  · exact ⟨arm true 0,-11250000,-8750000,
      ⟨by decide,by decide,by decide,(-10750000,-80500000),by decide,by decide⟩,
      by norm_num; linarith,by norm_num; linarith⟩
  by_cases u : x ≤ 7/8
  · exact ⟨fork,-8750000,8750000,
      ⟨by decide,by decide,by decide,(0,-88750000),by decide,by decide⟩,
      by norm_num; linarith,by norm_num; linarith⟩
  by_cases v : x ≤ 9/8
  · exact ⟨arm false 0,8750000,11250000,
      ⟨by decide,by decide,by decide,(10750000,-80500000),by decide,by decide⟩,
      by norm_num; linarith,by norm_num; linarith⟩
  by_cases w : x ≤ 23/8
  · exact ⟨arm false 1,11250000,28750000,
      ⟨by decide,by decide,by decide,(22000000,-82000000),by decide,by decide⟩,
      by norm_num; linarith,by norm_num; linarith⟩
  by_cases y : x ≤ 25/8
  · exact ⟨arm false 2,28750000,31250000,
      ⟨by decide,by decide,by decide,(30750000,-80500000),by decide,by decide⟩,
      by norm_num; linarith,by norm_num; linarith⟩
  exact ⟨arm false 3,31250000,48750000,
    ⟨by decide,by decide,by decide,(42000000,-82000000),by decide,by decide⟩,
    by norm_num; linarith,by norm_num; linarith⟩

def blocked (A : Set V2) (z : V2) : Prop :=
  (interior (convexHull ℝ A)).Nonempty ∧ z ∈ convexHull ℝ A

theorem horizontal {A : Set V2} {a b : ℝ} {v z : V2} (ord : a < b)
    (left : (a,-8) ∈ A) (right : (b,-8) ∈ A) (side : v ∈ A) (off : v.2 ≠ -8)
    (lo : a ≤ z.1) (hi : z.1 ≤ b) (lineY : z.2 = -8) : blocked A z := by
  have pos := sub_pos.mpr ord
  refine ⟨volume left right side ?_,?_⟩
  · simpa [Plane.det] using mul_ne_zero pos.ne' (sub_ne_zero.mpr off)
  let t := (z.1-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (by linarith) pos.le
  have hu : t ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  convert (convex_convexHull ℝ A) (subset_convexHull ℝ _ left) (subset_convexHull ℝ _ right)
    (sub_nonneg.mpr hu) ht (by ring) using 1
  apply Prod.ext
  · simp [t]; field_simp; ring
  simp [lineY]; ring

theorem triangle {A : Set V2} {x y z : V2} {a b : ℝ}
    (o : (0:V2) ∈ A) (p : x ∈ A) (q : y ∈ A) (nd : Plane.det x y ≠ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) (e : z = a • x + b • y) :
    blocked A z := by
  refine ⟨volume o p q (by simpa using nd),?_⟩
  rw [e]
  simpa using hull_three (x:=x) (y:=y) o (by simpa) (by simpa) ha hb hs

namespace Install
variable {F : Type} {D : Board F} {M : F → Motion} {s : ℤ} (w : Install D s)

theorem crossbar (h : D.rigid M) {z : V2} (hz : Socket.beam z) :
    ∃ i, blocked (w.area M (w.node i)) z := by
  obtain ⟨i,a,b,m,l,r⟩ := cover hz.2
  obtain ⟨p,e,t⟩ := m.width
  refine ⟨i,horizontal (a:=a/10000000) (b:=b/10000000)
    (div_lt_div_of_pos_right (by exact_mod_cast m.ordered) (by norm_num)) ?_ ?_
    (w.includes h e) ?_ l r hz.1⟩
  · have := w.includes h m.start
    norm_num [localPoint] at this; exact this
  · have := w.includes h m.finish
    norm_num [localPoint] at this; exact this
  change (p.2:ℝ)/10000000 ≠ -8
  intro eq
  apply t
  have : (p.2:ℝ) = -80000000 := by linarith
  exact_mod_cast this

theorem jaws (h : D.rigid M) {z : V2} (hz : Socket.jaws (1/10000000) 1 z) :
    ∃ i, blocked (w.area M (w.node i)) z := by
  obtain ⟨r,a,b,hr,ha,hb,hs,e⟩ := hz
  rcases hr with rfl|rfl
  · refine ⟨arm true 17,triangle (x:=(-1,-2)) (y:=(-1/10000000,1)) ?_ ?_ ?_
      (by norm_num [Plane.det]) ha hb hs (by simpa [neg_div] using e)⟩
    · have := w.includes h (i:=arm true 17) (p:=(0,0)) (by decide)
      norm_num [localPoint] at this; exact this
    · have := w.includes h (i:=arm true 17) (p:=(-10000000,-20000000)) (by decide)
      norm_num [localPoint] at this; exact this
    have := w.includes h (i:=arm true 17) (p:=(-1,10000000)) (by decide)
    norm_num [localPoint] at this ⊢; exact this
  refine ⟨arm false 17,triangle (x:=(1,-2)) (y:=(1/10000000,1)) ?_ ?_ ?_
    (by norm_num [Plane.det]) ha hb hs (by simpa using e)⟩
  · have := w.includes h (i:=arm false 17) (p:=(0,0)) (by decide)
    norm_num [localPoint] at this; exact this
  · have := w.includes h (i:=arm false 17) (p:=(10000000,-20000000)) (by decide)
    norm_num [localPoint] at this; exact this
  have := w.includes h (i:=arm false 17) (p:=(1,10000000)) (by decide)
  norm_num [localPoint] at this ⊢; exact this

theorem exclude (h : D.rigid M) {j : F} (ne : ∀ i, j ≠ w.node i)
    {z : V2} (inter : z ∈ interior (convexHull ℝ (w.area M j))) :
    ¬ Socket.jaws (1/10000000) 1 z ∧ ¬ Socket.beam z := by
  have avoid (t : ∃ i, blocked (w.area M (w.node i)) z) : False := by
    obtain ⟨i,vol,m⟩ := t
    exact (Lock.Plate.split (w.apart h.1 (ne i)) ⟨_,inter⟩ vol).excludes m inter
  exact ⟨fun e => avoid (w.jaws h e),fun e => avoid (w.crossbar h e)⟩

end Install
end VertexDecision.Universal.Bar
