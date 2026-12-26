import VertexDecision.UniversalDistrictHinge

noncomputable section
namespace VertexDecision.Universal.District
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate Member LeadsOf Address Parts endpiece)
open Distance (Routed Box Bounded near_iff)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End (Range)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (rate u)} {M : Sheet u h Q → Motion} {L : ℚ}
    {z : Slot} {i : Fin 8} {t : Build.Test} {k : Lattice.Parts Q}
    {A B : Set V2} {p x y c l r : V2} {b up key : Bool}
    {s d δ : ℝ} {S : LeadsOf u h Q}

open PhysicalHinge (Installed socket shift_view)
open Ten.Contact (tipPlate)
variable {mbr : Member} {Z : Member → Pose} {f : z.used (n+3*m)} {e : Build.code Q z 3 = some .hinge}
    {large : 10^9 ≤ u} {big : 40000 ≤ L}

open PhysicalHinge (stock width)
open Ten.Contact (lengthVec shortLink)

theorem stub_bounds (a : Range d (s^2)) (w : |width s| ≤ 1/10) :
    Box 0 (1/100) (shortLink s (width s)) := by
  rintro _ ⟨x,p,rfl⟩
  have q := Lock.Plate.link_direction (v:=lengthVec s) a.low
    (by simp [lengthVec]; linarith only [a.low]) (by simp [lengthVec]; linarith only [a.low]) w p
  rw [← near_iff,sub_zero,Lock.Plate.path,zero_add,sub_zero]
  obtain ⟨l,b⟩ := q
  exact ⟨l.trans (by linarith only [a.top]),by
    rw [abs_le]
    rcases b with b|b <;> simp only [lengthVec] at b ⊢ <;> constructor <;>
      linarith only [b,a.low,a.top]⟩

theorem stub (a : Range d (s^2)) (w : |width s| ≤ 1/10) (X : Pose) {p : V2}
    (k : x ∈ shortLink s (width s)) (u : p = X.view 0) : dist (X.view x) p ≤ 1/50 := by
  rw [u]
  exact Distance.rigid_limit (Lock.Plate.world_dist X.axes x 0)
    (stub_bounds a w x k) (by norm_num) (by norm_num)

def live (d : ℝ) (u : ℤ) (z : Slot) (Z : Member → Pose) (j : Member) :=
  (Z j).view '' PhysicalHinge.marks d u z j

theorem links (large : 10^9 ≤ u) (a : Range d (rate u^2))
    (lo : Slide.Near (1/100) l) (v : Installed d u z l r Z)
    (b : mbr = .first ∨ mbr = .last) :
    Box (focus z 3) (1/5) (live d u z Z mbr) := by
  obtain ⟨p,t⟩ := v.poses
  have w : |width (rate u)| ≤ 1/10 := by
    rw [width,abs_of_nonneg (sq_nonneg _)]
    exact (Lattice.tiny large).tolerance.2.2.2.trans (by norm_num)
  have q : dist ((Z .first).view 0) (focus z 3) ≤ 1/20 := by
    rw [t.tip,← near_iff]
    simp [Slide.Near,abs_le,Trace.firstTip,Slide.N] at lo ⊢
    repeat' first | apply And.intro | linarith only [a.low,a.top,lo]
  have r₁ : dist ((Z .last).view 0) ((Z .first).view 0) ≤ 1/50 := by
    rw [t.joint,← t.elbow]
    exact stub a w _ (Ten.Contact.rod_pins _ _ _).2 rfl
  rw [live,PhysicalHinge.actual]
  rintro _ ⟨x,hx,rfl⟩
  rcases b with rfl|rfl
  · exact (dist_triangle _ _ _).trans
      ((add_le_add (stub a w (Z .first) hx rfl) q).trans (by norm_num))
  have f := (dist_triangle _ _ _).trans (add_le_add r₁ q)
  exact (dist_triangle _ _ _).trans
    ((add_le_add (stub a w (Z .last) hx rfl) f).trans (by norm_num))

theorem strip_hinge (large : 10^9 ≤ u) (a : Range d (rate u^2))
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) r) (v : Installed d u z l r Z)
    (mbr : Member) : ∀ x ∈ live d u z Z mbr, strip (focus z 3) l r mbr x := by
  have m (up key : Bool) (x : V2) (e : x ∈ live d u z Z (socket up key)) :
      strip (focus z 3) l r (socket up key) x := by
    obtain ⟨_,g⟩ := v.poses
    rw [live,PhysicalHinge.actual,g.side] at e
    obtain ⟨p,hp,rfl⟩ := e
    rw [shift_view,add_comm]
    cases key
    · exact tip_strip a lo hi up _ hp
    exact key_strip a lo hi up _ hp
  cases mbr with
  | top => exact m true false
  | low => exact m false false
  | upperKey => exact m true true
  | lowerKey => exact m false true
  | first | last =>
    intro x hx
    have l := near_iff.mpr (links large a lo v (by first | left; rfl | right; rfl) x hx)
    simp [strip,leftX,rightX,floorY,roofY,Slide.Near,abs_le] at l ⊢
    repeat' first | apply And.intro | linarith only [l]

end VertexDecision.Universal.District
