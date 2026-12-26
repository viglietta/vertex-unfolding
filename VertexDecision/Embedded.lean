import VertexDecision.PlateWidth

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s r h w ρ : ℝ} {A : Set V2} {x y : V2} {own : Bool}

theorem tag_width (pos : 0 < r) (h : ℝ) : ExceedsWidth (tagNine r h) (19*r/20) := by
  apply test_width
  intro v unit bad
  have a := abs_le.mp (bad (r,r/3) (by simp [tagNine]) 0 (by simp [tagNine]))
  have b := abs_le.mp (bad (r,-(r/3)) (by simp [tagNine]) 0 (by simp [tagNine]))
  have c := abs_le.mp (bad (r/2,r) (by simp [tagNine]) (r/2,-r) (by simp [tagNine]))
  simp [dot2] at a b c
  have bound : |v.2| ≤ 19/40 := by
    apply abs_le.mpr
    constructor <;> apply le_of_mul_le_mul_left _ pos <;> linarith
  have k : |v.1| ≤ 19/20 - |v.2|/3 := by
    rw [abs_le]
    rcases le_total v.2 0 with h|h
    · rw [abs_of_nonpos h]
      constructor <;> apply le_of_mul_le_mul_left _ pos <;> linarith
    · rw [abs_of_nonneg h]
      constructor <;> apply le_of_mul_le_mul_left _ pos <;> linarith
  have m := sq_le_sq' (abs_le.mp k).1 (abs_le.mp k).2
  have sq := mul_le_mul_of_nonneg_right bound (abs_nonneg v.2)
  rw [←pow_two, sq_abs] at sq
  rw [show (19/20 - |v.2|/3)^2 = (19/20)^2 - 19/30*|v.2| + v.2^2/9 by
    rw [←sq_abs v.2]; ring] at m
  unfold sq2 dot2 at unit
  linarith [abs_nonneg v.2]

private theorem spatial_dot {P : V2 → V3}
    (rigid : ∀ a ∈ A, ∀ b ∈ A, sq3 (P a-P b) = ρ^2*sq2 (a-b))
    {a b c d : V2} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    dot3 (P a-P b) (P c-P d) = ρ^2 * dot2 (a-b) (c-d) := by
  have i := rigid _ ha _ hd
  have j := rigid _ hb _ hc
  have k := rigid _ ha _ hc
  have l := rigid _ hb _ hd
  simp only [dot3,sq3,dot2,sq2,Prod.fst_sub,Prod.snd_sub] at i j k l ⊢
  linear_combination (i+j-k-l)/2

theorem width_spatial {P : V2 → V3} {S : V3 → Prop} (scale : 0 < ρ)
    (rigid : ∀ a ∈ A, ∀ b ∈ A, sq3 (P a-P b) = ρ^2*sq2 (a-b))
    (incl : ∀ x ∈ A, S (P x))
    (o : 0 ∈ A) (hx : x ∈ A) (hy : y ∈ A) (d : det x y ≠ 0)
    (width : ExceedsWidth A w) : Width3 S (ρ*w) := by
  have dx : sq3 (P x-P 0) = ρ^2*sq2 x := by simpa using rigid _ hx _ o
  have dy : sq3 (P y-P 0) = ρ^2*sq2 y := by simpa using rigid _ hy _ o
  have e : dot3 (P x-P 0) (P y-P 0) = ρ^2*dot2 x y := by
    simpa using spatial_dot rigid hx o hy o
  refine ⟨P 0,P x,P y,incl _ o,incl _ hx,incl _ hy,?_,?_⟩
  · rw [e,dx,dy]
    have k : 0 < ρ^4 * (det x y)^2 := by positivity
    simp only [sq2,dot2,det] at k ⊢
    linarith only [k]
  intro s t unit
  let n := (s*ρ) • x + (t*ρ) • y
  have length : sq2 n = 1 := by
    have eq : sq3 (s • (P x-P 0) + t • (P y-P 0)) =
        s^2*sq3 (P x-P 0)+t^2*sq3 (P y-P 0)+2*s*t*dot3 (P x-P 0) (P y-P 0) := by
      simp [sq3,dot3]
      ring
    rw [eq,dx,dy,e] at unit
    simp [n,sq2,dot2] at unit ⊢
    linarith
  obtain ⟨a,ha,b,hb,h⟩ := width n length
  refine ⟨P a,P b,incl _ ha,incl _ hb,?_⟩
  have eq : dot3 (s • (P x-P 0) + t • (P y-P 0)) (P a-P b) =
      ρ * dot2 n (a-b) := by
    calc
      _ = s*dot3 (P x-P 0) (P a-P b) + t*dot3 (P y-P 0) (P a-P b) := by
        simp [dot3]
        ring
      _ = _ := by
        rw [spatial_dot rigid hx o ha hb,spatial_dot rigid hy o ha hb]
        simp [dot2,n]
        ring
  rw [eq]
  exact mul_lt_mul_of_pos_left h scale

theorem physical_width {P : V2 → V3} {S : V3 → Prop} {a : Pattern own}
    (pos : 0 < s) (sm : s ≤ 1/10000) (ok : a.admissible)
    (rigid : ∀ x ∈ face s a, ∀ y ∈ face s a, sq3 (P x-P y) = (2/5)^2*sq2 (x-y))
    (incl : ∀ x ∈ face s a, S (P x)) : Width3 S (6/5) := by
  have d : det (short s) (shortBack s) ≠ 0 := by
    have eq : det (short s) (shortBack s) = -eta s := by simp [det,short,shortBack]; ring
    rw [eq]
    exact neg_ne_zero.mpr (by unfold eta; positivity)
  rw [show (6/5:ℝ) = 2/5*3 by norm_num]
  exact width_spatial (by norm_num : (0:ℝ) < 2/5) rigid incl (contains s a (by simp [reference]))
    (contains s a (by simp [reference])) (contains s a (by simp [reference])) d (width pos sm ok)

theorem physical_tag_width {P : V2 → V3} {S : V3 → Prop}
    (pos : 0 < s) (scale : 0 < ρ)
    (rigid : ∀ x ∈ tagShape s, ∀ y ∈ tagShape s, sq3 (P x-P y) = ρ^2*sq2 (x-y))
    (incl : ∀ x ∈ tagShape s, S (P x)) : Width3 S (ρ*(19*(2*s)/20)) := by
  apply width_spatial (x := (2*s,2*s/3)) (y := (2*s,-(2*s/3))) scale rigid incl
  · simp [tagShape,tagNine]
  · simp [tagShape,tagNine]
  · simp [tagShape,tagNine]
  · apply ne_of_lt
    simp only [det]
    nlinarith [sq_pos_of_pos pos]
  · exact tag_width (by positivity) _

end VertexDecision.Lock.Plate
