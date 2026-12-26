import VertexDecision.Altitude
import VertexDecision.VectorCost

noncomputable section
namespace VertexDecision.Cell
open Flare Flare.Plane
variable {a b c x : V2} {n : ℕ}

theorem center_cost (ha : SmallRat2 n a) (hb : SmallRat2 n b) (hc : SmallRat2 n c) :
    SmallRat2 (24*(n+1)) (center a b c) := by
  have z := hb.sub ha
  have u := (z.dot (hc.sub ha)).div z.sq
  exact ((hc.add (ha.add (z.smul u))).smul SmallRat.two.inv).mono (by omega)

private theorem back (a b : V2) : sq2 (a-b) = sq2 (b-a) := by
  simp [sq2,dot2];ring

theorem balanced_cost (tri : 0 < turn a b c)
    (ha : SmallRat2 n a) (hb : SmallRat2 n b) (hc : SmallRat2 n c) :
    ∃ x, SmallRat2 (24*(n+1)) x ∧ Balanced a b c x := by
  have req := center_balanced tri
  have second := center_balanced (show 0 < turn b c a by rwa [← rotate])
  have third := center_balanced (show 0 < turn c a b by rwa [rotate])
  by_cases h : sq2 (c-a) ≤ sq2 (b-a)
  · by_cases g : sq2 (c-b) ≤ sq2 (b-a)
    · exact ⟨_,center_cost ha hb hc,req h g⟩
    · have e := le_of_not_ge g
      rw [back a b,back a c] at second
      exact ⟨_,center_cost hb hc ha,(second e (h.trans e)).rotate.rotate⟩
  · have e := le_of_not_ge h
    by_cases g : sq2 (c-b) ≤ sq2 (c-a)
    · rw [back a c,back b c] at third
      exact ⟨_,center_cost hc ha hb,(third g e).rotate⟩
    · have d := le_of_not_ge g
      rw [back a b,back a c] at second
      exact ⟨_,center_cost hb hc ha,(second (e.trans d) d).rotate.rotate⟩

theorem turn_cost (ha : SmallRat2 n a) (hb : SmallRat2 n b) (hc : SmallRat2 n c) :
    SmallRat (8*n+5) (turn a b c) :=
  (((hb.sub ha).1.mul (hc.sub ha).2).sub
    ((hb.sub ha).2.mul (hc.sub ha).1)).mono (by omega)

def tinyMove (n : ℕ) : ℝ := (2^(2*n):ℝ)⁻¹

theorem small_change {a b t : ℝ} (u : SmallRat n a) (v : SmallRat n b)
    (p : 0 < a) (l : 0 ≤ t) (h : t < tinyMove n) :
    0 < a+t*b := by
  have base : (2^n:ℝ)⁻¹ ≤ a := by simpa [abs_of_pos p] using u.gap p.ne'
  have e : t*|b| < (2^n:ℝ)⁻¹ := by
    have k : 0 < (2:ℝ)^n := by positivity
    rw [tinyMove,two_mul,pow_add] at h
    refine (mul_le_mul_of_nonneg_left v.le l).trans_lt ((mul_lt_mul_of_pos_right h k).trans_le ?_)
    have ne := k.ne'
    exact le_of_eq (by field_simp)
  linarith only [e,base,mul_le_mul_of_nonneg_left (neg_le_abs b) l]

theorem Faces.shifted (f : Faces a b x) (ha : SmallRat2 n a) (hb : SmallRat2 n b)
    (hx : SmallRat2 n x) {t : ℝ} (l : 0 ≤ t) (h : t < tinyMove (8*n+5)) :
    Faces a b (x.1+t,x.2) := by
  have p := small_change (turn_cost hx ha hb) ((ha.sub hb).2.mono (by omega)) f.1 l h
  have q := small_change (((hb.sub ha).dot (hx.sub ha)).mono (by omega))
    ((hb.sub ha).1.mono (by omega)) f.2.1 l h
  have r := small_change (((ha.sub hb).dot (hx.sub hb)).mono (by omega))
    ((ha.sub hb).1.mono (by omega)) f.2.2 l h
  simp only [Faces,turn,det,dot2,Prod.fst_sub,Prod.snd_sub] at p q r ⊢
  exact ⟨by linarith only [p],by linarith only [q],by linarith only [r]⟩

theorem Balanced.shifted (f : Balanced a b c x) (ha : SmallRat2 n a) (hb : SmallRat2 n b)
    (hc : SmallRat2 n c) (hx : SmallRat2 n x) {t : ℝ} (l : 0 ≤ t) (h : t < tinyMove (8*n+5)) :
    Balanced a b c (x.1+t,x.2) :=
  ⟨f.1.shifted ha hb hx l h,f.2.1.shifted hb hc hx l h,f.2.2.shifted hc ha hx l h⟩

end VertexDecision.Cell
