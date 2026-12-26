import VertexDecision.ConnectorProbe
import VertexDecision.Receiver

noncomputable section
namespace VertexDecision.Ten
open Flare Branches
open Narrow (Small)

theorem room {L D u h r c s : ℝ} {a : Turn} (ha : Small a)
    (big : 40000 ≤ L) (ld : L ≤ D) (du : D ≤ 2*L)
    (pr : 0 < r) (ur : r ≤ 1/20000) (lt : 0 ≤ u) (ut : u ≤ 1/100)
    (lo : 1/2 ≤ D*u+h) (hi : D*u+h ≤ 2) (eo : -1 ≤ h)
    (coarse : 99/100 ≤ c) (unit : c^2+s^2 = 1) (angle : (2*L+4)*|s| < a.s) :
    level D u h h r a c s < 0 := by
  obtain ⟨_,g⟩ := gap_bounds ha pr ur lt ut
  obtain ⟨f,w⟩ := weight_bounds ha pr ur lt ut lo hi
  have cp : 0 < c := by linarith
  have ct : c ≤ 1 := by nlinarith only [unit,sq_nonneg s]
  have loss : 1-c ≤ |s| := by
    nlinarith only [unit,sq_abs s,abs_nonneg s,mul_nonneg cp.le (sub_nonneg.mpr ct)]
  have o := mul_le_mul_of_nonpos_right eo (sub_nonpos.mpr ct)
  have wt := (mul_le_mul_of_nonneg_left (le_abs_self s)
    (show 0 ≤ weight D u h r a by linarith only [f,ld,big])).trans
    (mul_le_mul_of_nonneg_right (w.trans (by linarith : D+3 ≤ 2*L+3)) (abs_nonneg s))
  rw [level_eq]
  linarith only [wt,loss,o,angle,mul_le_mul_of_nonneg_right g cp.le,
    mul_le_mul_of_nonneg_left coarse ha.2.1,ha.2.1]

def StrictSeries (a : ℕ → Turn) (m : ℕ) (r : ℝ) : Prop :=
  (∀ i, i < m → Narrow.height (Narrow.tip (a i) (a (i+1))) < 0) ∧
  Narrow.height (penTip (a m) (a (m+1))) < 0 ∧
  (endTip r (a (m+1)) (a (m+2))).1 + 1 < 0

theorem opening (m : ℕ) {ε L : ℝ} (big : 40000 ≤ L) (pos : 0 < ε) :
    let r := Connector.long L
    let q := Connector.short L
    ∃ (a : ℕ → Turn) (δ : ℝ), 0 < δ ∧
      (∀ i, Small (a i) ∧ 0 < (a i).s ∧ (a i).s < ε) ∧
      StrictSeries a m r ∧ StrictSeries a m q ∧
      ∀ t : Turn, 99/100 ≤ t.c → |t.s| < δ →
        level (2*L) (17/20/L) (-9/20) (-9/20) r (a (m+2)) t.c t.s < 0 ∧
        level L (11/20/L) 0 0 q (a (m+2)) t.c (-t.s) < 0 := by
  intro r q
  obtain ⟨a,w,h⟩ := Narrow.positive_schedule pos
  have k := (Connector.design big).1
  have series (v : ℝ) (cap : v ≤ 1/20000) : StrictSeries a m v := by
    have last (i) := strict_tail (w i).1 (w (i+1)).1 cap (w (i+1)).2.1 (h i)
    exact ⟨fun i _ => Narrow.strict_step (w i).1 (w (i+1)).1 (w (i+1)).2.1 (h i),
      (last m).1,(last (m+1)).2⟩
  have lp : 0 < L := by linarith
  refine ⟨a,(a (m+2)).s/(2*L+4),div_pos (w _).2.1 (by positivity),
    w,series r k.u,series q k.u',?_⟩
  intro t co tiny
  have bound := (lt_div_iff₀' (by positivity : 0 < 2*L+4)).mp tiny
  have u : L*(11/20/L) = 11/20 := by field_simp
  have v : L*(17/20/L) = 17/20 := by field_simp
  constructor
  · exact room (w _).1 big (by linarith) le_rfl k.p k.u (by positivity)
      (by rw [div_le_iff₀ lp]; linarith) (by linarith) (by linarith) (by norm_num)
      co t.unit bound
  exact room (w _).1 big le_rfl (by linarith) k.p' k.u' (by positivity)
    (by rw [div_le_iff₀ lp]; linarith) (by linarith) (by linarith) (by norm_num)
    co (by rw [neg_sq]; exact t.unit) (by rwa [abs_neg])

end VertexDecision.Ten
