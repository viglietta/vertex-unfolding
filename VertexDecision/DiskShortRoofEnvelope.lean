import VertexDecision.DiskShortRoofTilt
import VertexDecision.DiskDiameter

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Profile.Path

variable {s : Path c t W o z} {D : ShortBand.Panel → Pt → V2}

def Apex (c : Profile) (q t : ℝ) (W : V3) :=
  ∃ j : Fin 29, W = c.C.candidate q (1000*c.C.M*t) j

theorem envelope (near : c.Close t) (ok : c.C.Valid q) (tp : 0 < t) (top : Apex c q t W)
    (x : Pt) : DiskStrict.Envelope c.C.O (c.pos t W x) (c.C.M*t) := by
  have mp : 0 < c.C.M := by linarith only [c.C.big]
  have z := mul_pos mp tp
  rcases x with k|(_|i)
  · have a := near 0 k
    have e : c.foot 0 = c.C.O := by
      rw [c.foot_eq,(by decide : ∀ g, orig g 0 = 0) c.g]
      simp [anchor,Chart.anchor,Chart.world]
    rw [e] at a
    change DiskStrict.Envelope c.C.O (c.anchor k) (c.C.M*t)
    have m := mul_le_mul_of_nonneg_right c.C.big tp.le
    unfold DiskStrict.Envelope
    rw [abs_sub_comm,abs_sub_comm (c.anchor k).2.1,abs_sub_comm (c.anchor k).2.2]
    exact ⟨by linarith only [a.x,m,tp],by linarith only [a.y,m,tp],by linarith only [a.z,m,tp]⟩
  · obtain ⟨j,rfl⟩ := top
    rw [mul_assoc]
    exact DiskStrict.Envelope.tip ok z j
  obtain ⟨a,b,d⟩ := DiskStrict.ray_size (near.ray ok i) c.C.big tp
  change DiskStrict.Envelope c.C.O (c.point t i) (c.C.M*t)
  exact ⟨by linarith only [a],by linarith only [b,z],by linarith only [d,z]⟩

theorem Stage.width (h : Stage s D) (near : c.Close t) (ok : c.C.Valid q)
    (tp : 0 < t) (top : Apex c q t W) (f : ShortBand.Panel) (a : Pt) (ha : has c.g f a) :
    ∀ x ∈ shape c D f, ‖x-D f a‖ ≤ 3100*(c.C.M*t) := by
  have mp : 0 < c.C.M := by linarith only [c.C.big]
  apply closed_bound
  rintro _ ⟨b,hb,rfl⟩
  apply norm_sq _ (by positivity)
  rw [h.laid.metric f b a hb ha]
  exact (envelope near ok tp top b).distance (envelope near ok tp top a)

theorem Stage.extent (h : Stage s D) (near : c.Close t) (ok : c.C.Valid q)
    (tp : 0 < t) (top : Apex c q t W) (f : ShortBand.Panel) (x : V2) (hx : x ∈ shape c D f) :
    ‖x-seat c D o‖ ≤ 162000*c.C.M*t := by
  have mp : 0 < c.C.M := by linarith only [c.C.big]
  let a := 3100*(c.C.M*t)
  have bound (u : Slot) : ∀ y ∈ shape c D (order o u),
      ‖y-seat c D o‖ ≤ ((no u:ℝ)+1)*a := by
    suffices ∀ n : ℕ, ∀ v : Slot, no v = n → ∀ y ∈ shape c D (order o v),
        ‖y-seat c D o‖ ≤ ((n:ℝ)+1)*a from this _ _ rfl
    intro n
    induction n with
    | zero =>
      intro v he y hy
      have eq : v = (0,0) := (by decide : ∀ w, no w = 0 → w = (0,0)) v he
      rw [eq,show order o (0,0) = side o from home o] at hy
      simp only [Nat.cast_zero,zero_add,one_mul]
      exact h.width near ok tp top (side o) (shoulder c o) ⟨rfl,.inl rfl⟩ y hy
    | succ n ih =>
      intro v he y hy
      have diff : v ≠ (0,0) := by rintro rfl; simp [no] at he
      have prev' := prev v diff
      have d := (h.laid.join prev').1
      have z := h.width near ok tp top _ _ d.2.1 y hy
      have old := ih _ (Nat.succ.inj (prev'.trans he)) _
        (subset_convexHull ℝ _ ⟨_,d.1,rfl⟩)
      rw [d.2.2] at old
      apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add z old).trans _)
      simp only [Nat.cast_succ,a]
      exact le_of_eq (by ring)
  obtain ⟨u,rfl⟩ := (order_bij o).2 f
  have le : (no u:ℝ)+1 ≤ 44 := by
    have b : (no u:ℝ) ≤ 43 := by exact_mod_cast (by decide : ∀ v, no v ≤ 43) u
    linarith only [b]
  exact (bound u _ hx).trans ((mul_le_mul_of_nonneg_right le (by unfold a; positivity)).trans
    (by unfold a; linarith only [mul_pos mp tp]))

end VertexDecision.DiskSection.ShortBand.Profile.Roof
