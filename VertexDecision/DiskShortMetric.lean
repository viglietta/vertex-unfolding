import VertexDecision.DiskShortSection
import VertexDecision.DiskShortSeats
import VertexDecision.DiskTip

noncomputable section
namespace VertexDecision.DiskSection.ShortBand
open Flare DiskArms

structure Profile where
  C : Chart
  g : Fin 3

namespace Profile

variable (c : Profile)

abbrev idx := keep c.g
abbrev point (t : ℝ) (i : Index) := c.C.point t (c.idx i)
abbrev foot (i : Index) := c.C.foot (c.idx i)
abbrev rate (i : Index) := c.C.rate (c.idx i)
abbrev gap (i : Index) := c.C.gap (c.idx i)
abbrev level := c.C.level
abbrev anchor := c.C.anchor
def tangent (i : Index) := c.rate (next i)-c.rate i

theorem preserved : ∀ g i,
    (node g (next i)).x = (DiskSection.node (DiskSection.next (keep g i))).x ∧
    (keep g (next i) = DiskSection.next (keep g i) ∨
      (orig g (next i) = orig g i ∧ keep g i ≠ 8 ∧ keep g i ≠ 17 ∧ keep g i ≠ 27)) := by
  decide

theorem foot_eq (i : Index) : c.foot i = c.anchor (orig c.g i) := c.C.foot_eq _
theorem gap_nonnegative (i : Index) : 0 ≤ c.gap i := c.C.gap_nonnegative _
theorem level_foot (i : Index) : c.level.atPt (c.foot i) = 0 := c.C.level_foot _
theorem level_point (i : Index) (t : ℝ) : c.level.atPt (c.point t i) = t := c.C.level_point _ _
theorem point_zero (i : Index) : c.point 0 i = c.foot i := c.C.point_zero _

theorem foot_gap (i : Index) :
    c.foot (next i)-c.foot i = c.gap i • c.tangent i := by
  rcases (preserved c.g i).2 with h|⟨e,a,b,d⟩
  · unfold tangent rate foot idx
    rw [h]
    exact c.C.foot_gap _
  have z : c.gap i = 0 := by simp [gap,idx,Chart.gap,a,b,d]
  rw [c.foot_eq,c.foot_eq,e,z,zero_smul,sub_self]

theorem point_gap (i : Index) (t : ℝ) :
    c.point t (next i) = c.point t i+(c.gap i+t) • c.tangent i := by
  change c.foot (next i) + t • c.rate (next i) =
    c.foot i + t • c.rate i + (c.gap i+t) • c.tangent i
  rw [sub_eq_iff_eq_add.mp (c.foot_gap i),add_smul,tangent,smul_sub t]
  abel

theorem place_vertex {t : ℝ} (tp : 0 < t) (i : Index) :
    c.C.place t (vertex c.g (c.C.ratioAt t) c.C.h i) = c.point t i := c.C.place_vertex tp _

def segmentAt (t : ℝ) (i : Index) (z : V3) :=
  ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = 1 ∧ z = r • c.point t i+s • c.point t (next i)

theorem pull {t : ℝ} {i : Index} {z : V3} (tp : 0 < t) (hz : c.segmentAt t i z) :
    ∃ x, On c.g (c.C.ratioAt t) c.C.h i x ∧ c.C.place t x = z := by
  obtain ⟨r,s,hr,hs,eq,rfl⟩ := hz
  refine ⟨_,⟨r,s,hr,hs,eq,rfl⟩,?_⟩
  rw [c.C.place_linear _ _ _ _ _ eq,c.place_vertex tp,c.place_vertex tp]

theorem proper_section {t : ℝ} {i j : Index} {z : V3} (tp : 0 < t) (ij : i ≠ j)
    (a : c.segmentAt t i z) (b : c.segmentAt t j z) :
    (next i = j ∧ z = c.point t j) ∨ (next j = i ∧ z = c.point t i) := by
  obtain ⟨x,hx,rfl⟩ := c.pull tp a
  obtain ⟨y,hy,e⟩ := c.pull tp b
  have ex := c.C.place_injective tp e
  subst y
  rcases simple (c.C.ratio_pos tp).le c.C.ratio ij hx hy with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact .inl ⟨k,c.place_vertex tp _⟩
  · exact .inr ⟨k,c.place_vertex tp _⟩

theorem point_injective {t : ℝ} (tp : 0 < t) : Function.Injective (c.point t) := by
  intro i j eq
  rw [← c.place_vertex tp,← c.place_vertex tp] at eq
  exact injective c.g (c.C.ratio_pos tp).le c.C.ratio (c.C.place_injective tp eq)

open Chart (project)

theorem nonflat_section {t : ℝ} (tp : 0 < t) (i : Index) :
    Plane.det (project (c.point t (next i))-project (c.point t i))
      (project (c.point t (next (next i)))-project (c.point t i)) ≠ 0 := by
  have det (p q r : V2) :
      Plane.det (project (c.C.place t q)-project (c.C.place t p))
        (project (c.C.place t r)-project (c.C.place t p)) =
      c.C.sign*c.C.μ*(c.C.unitAt t)^2*Plane.det (q-p) (r-p) := by
    simp [project,Chart.place,Chart.world,Plane.det]
    ring
  simp only [← c.place_vertex tp,det]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero c.C.sign_ne c.C.off)
    (pow_ne_zero 2 (c.C.scale_pos tp).ne')) (nonflat c.g (c.C.ratio_pos tp).le c.C.ratio i)


theorem horizontal {t : ℝ} (tp : 0 < t) (i : Index) :
    (c.point t i).1 ≠ (c.point t (next i)).1 := by
  intro eq
  rw [← c.place_vertex tp,← c.place_vertex tp] at eq
  simp only [Chart.place,Chart.world] at eq
  exact distinct c.g (c.C.ratio_pos tp).le c.C.ratio i
    (mul_left_cancel₀ (c.C.scale_pos tp).ne' (mul_left_cancel₀ c.C.sign_ne (add_left_cancel eq)))

theorem alternating (i : Index) :
    (c.C.sign*c.C.vx (c.idx i) ≤ -c.C.M/3 ∧ c.C.M/3 ≤ c.C.sign*c.C.vx (c.idx (next i))) ∨
    (c.C.M/3 ≤ c.C.sign*c.C.vx (c.idx i) ∧ c.C.sign*c.C.vx (c.idx (next i)) ≤ -c.C.M/3) := by
  have e : c.C.vx (c.idx (next i)) = c.C.vx (DiskSection.next (c.idx i)) := by
    unfold Chart.vx
    rw [show (DiskSection.node (c.idx (next i))).x = _ from (preserved c.g i).1]
  rw [e]
  exact c.C.alternating _

theorem near {q t : ℝ} (ok : c.C.Valid q) (i : Index) (p : V3)
    (a : Nearby t (c.foot i) p) (b : Nearby t (c.foot (next i)) p) :
    (Left c.C.M t p (c.point t i) ∧ Right c.C.M t p (c.point t (next i))) ∨
      (Left c.C.M t p (c.point t (next i)) ∧ Right c.C.M t p (c.point t i)) := by
  rcases c.alternating i with ⟨l,r⟩|⟨r,l⟩
  · exact Or.inl ⟨⟨_,_,a,ok.speed _,rfl,l⟩,⟨_,_,b,ok.speed _,rfl,r⟩⟩
  exact Or.inr ⟨⟨_,_,b,ok.speed _,rfl,l⟩,⟨_,_,a,ok.speed _,rfl,r⟩⟩

theorem flat {q t : ℝ} (ok : c.C.Valid q) (tp : 0 < t) (i : Index) (p : V3)
    (a : Nearby t (c.foot i) p) (b : Nearby t (c.foot (next i)) p) :
    ∃ x y, Branches.FlatPanel p (c.point t i) (c.point t (next i))
      (DiskArms.scale t) (DiskArms.tilt c.C.M) x y := by
  rcases c.near ok i p a b with ⟨l,r⟩|⟨l,r⟩
  · exact panel l r c.C.big tp
  exact reverse_panel l r c.C.big tp

end Profile
end VertexDecision.DiskSection.ShortBand
