import VertexDecision.CornerRings

noncomputable section
namespace VertexDecision
open Flare Plane Cell Filter _root_.Topology

namespace Compass
variable {a b c u : V2}

def inset (a b : V2) (t : ℝ) := a+t • unit (b-a)

theorem turn_shift (p a b c : V2) (t : ℝ) :
    turn (p+t • a) (p+t • b) (p+t • c) = t^2 * turn a b c := by
  simp [turn,det]
  ring

theorem approach (h : a ≠ b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Along a b (inset a b t) := by
  have p := Real.sqrt_pos.mpr (pos (sub_ne_zero.mpr h.symm))
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds p).filter_mono nhdsWithin_le_nhds] with t ht k
  change 0 < t at ht
  change t < Real.sqrt (sq2 (b-a)) at k
  exact ⟨t / Real.sqrt (sq2 (b-a)),div_pos ht p,(div_lt_one p).mpr k,
    by rw [div_eq_mul_inv,mul_smul]; rfl⟩

theorem move_both (a b : V2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x,
      0 < turn a b x → 0 < turn (inset a b t) (inset b a t) x := by
  let A := (Real.sqrt (sq2 (b-a)))⁻¹
  let B := (Real.sqrt (sq2 (a-b)))⁻¹
  have p : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 - t*(A+B) := by
    have cont : Continuous (fun t : ℝ => 1-t*(A+B)) := by fun_prop
    exact continuous_const.continuousAt.eventually_lt cont.continuousAt
      (show (0:ℝ) < 1-0*(A+B) by simp)
  filter_upwards [p.filter_mono nhdsWithin_le_nhds] with t ht x hx
  have eq : turn (inset a b t) (inset b a t) x = (1-t*(A+B))*turn a b x := by
    simp [inset,unit,turn,det,A,B]
    ring
  rw [eq]
  exact mul_pos ht hx

theorem side_interpolate {p q : V2} (h : Along a b u)
    (x : 0 ≤ turn p q a) (y : 0 ≤ turn p q b)
    (strict : 0 < turn p q a ∨ 0 < turn p q b) : 0 < turn p q u := by
  obtain ⟨t,g,k,rfl⟩ := h
  have eq : turn p q (a+t • (b-a)) = (1-t)*turn p q a + t*turn p q b := by
    simp [turn,det]
    ring
  rw [eq]
  exact strict.elim
    (fun s => add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr k) s) (mul_nonneg g.le y))
    (fun s => add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr k.le) x) (mul_pos g s))

theorem chop_limit {p x : V2} (u : p ≠ a) (v : p ≠ b)
    (a₁ : 0 ≤ turn a p x) (a₂ : 0 ≤ turn p b x)
    (s : 0 < turn a p x ∨ 0 < turn p b x) :
    0 < det (unit (b-p)-unit (a-p)) (x-p) := by
  have eq : det (unit (b-p)-unit (a-p)) (x-p) =
      (Real.sqrt (sq2 (a-p)))⁻¹ * turn a p x +
      (Real.sqrt (sq2 (b-p)))⁻¹ * turn p b x := by
    simp [unit,det,turn]
    ring
  rw [eq]
  have h := inv_pos.mpr (Real.sqrt_pos.mpr (pos (sub_ne_zero.mpr u.symm)))
  have k := inv_pos.mpr (Real.sqrt_pos.mpr (pos (sub_ne_zero.mpr v.symm)))
  exact s.elim (fun l => add_pos_of_pos_of_nonneg (mul_pos h l) (mul_nonneg k.le a₂))
    (fun l => add_pos_of_nonneg_of_pos (mul_nonneg h.le a₁) (mul_pos k l))

theorem chop (p a b x d : V2)
    (h : 0 < det (b-a) (x-p)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < turn (p+t • a) (p+t • b) (x+t • d) := by
  let z := fun t : ℝ => det (b-a) (x+t • d-(p+t • a))
  have cont : Continuous z := by unfold z det; fun_prop
  have low : ∀ᶠ t : ℝ in 𝓝 0, 0 < z t :=
    continuous_const.continuousAt.eventually_lt cont.continuousAt (show (0:ℝ) < z 0 by simpa [z])
  filter_upwards [self_mem_nhdsWithin, low.filter_mono nhdsWithin_le_nhds] with t ht k
  have eq : turn (p+t • a) (p+t • b) (x+t • d) = t*z t := by
    simp [turn,z,det]
    ring
  rw [eq]
  exact mul_pos ht k

end Compass

namespace Cap.Pins
open Plates Compass

variable {U K R : Type} (A : Pins U K R)

def lowAt (X : A.Bottom → V2) (t : ℝ) (w : Belt R) :=
  X (A.plates.ground w) + t • A.ray X w

theorem low_zero (X : A.Bottom → V2) (x : R) (t : ℝ) :
    A.lowAt X t (x,0) = inset (A.site X x) (A.site X (A.along x)) t := by
  change A.site X x + t • outputRay (A := A) X (A.along.symm x) = _
  rw [outputRay,Equiv.apply_symm_apply]
  rfl

theorem low_one (X : A.Bottom → V2) (x : R) (t : ℝ) :
    A.lowAt X t (x,1) = inset (A.site X (A.along x)) (A.site X x) t := rfl

theorem low_start (z : Token R) (u : U) (h : A.plates.loc z = .inl u) :
    ∃ y, A.owner y = u ∧ (z = (y,0) ∨ z = (y,4)) := by
  rcases z with ⟨x,i⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> cases h
  · exact ⟨x,rfl,.inl rfl⟩
  · exact ⟨x,rfl,.inr rfl⟩

theorem low_center (z : Token R) (b : A.Bottom) (h : A.plates.loc z = .inr b) :
    A.plates.ground (A.plates.low z) = b := by
  obtain ⟨x,i,rfl,rfl⟩ := A.readRing _ _ h
  exact (A.onRing x i).2

end Cap.Pins
end VertexDecision
