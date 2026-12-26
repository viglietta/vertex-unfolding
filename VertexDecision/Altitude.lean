import VertexDecision.Cell
import Mathlib.Algebra.Field.Subfield.Basic

noncomputable section
namespace VertexDecision.Cell
open Flare Flare.Plane

def Defined (K : Subfield ℝ) (x : V2) : Prop := x.1 ∈ K ∧ x.2 ∈ K
def Faces (a b x : V2) : Prop :=
  0 < turn x a b ∧ 0 < dot2 (b-a) (x-a) ∧ 0 < dot2 (a-b) (x-b)
def Balanced (a b c x : V2) : Prop := Faces a b x ∧ Faces b c x ∧ Faces c a x

variable {a b c x y : V2} {K : Subfield ℝ}

theorem Defined.add (h : Defined K a) (k : Defined K b) : Defined K (a+b) :=
  ⟨K.add_mem h.1 k.1,K.add_mem h.2 k.2⟩

theorem Defined.sub (h : Defined K a) (k : Defined K b) : Defined K (a-b) :=
  ⟨K.sub_mem h.1 k.1,K.sub_mem h.2 k.2⟩

theorem Defined.scale (h : Defined K a) {r : ℝ} (k : r ∈ K) : Defined K (r • a) :=
  ⟨K.mul_mem k h.1,K.mul_mem k h.2⟩

theorem Defined.dot (h : Defined K a) (k : Defined K b) : dot2 a b ∈ K :=
  K.add_mem (K.mul_mem h.1 k.1) (K.mul_mem h.2 k.2)

theorem Balanced.rotate (h : Balanced a b c x) : Balanced b c a x :=
  ⟨h.2.1,h.2.2,h.1⟩

theorem Balanced.inner (h : Balanced a b c x) : Fan x a b c :=
  ⟨h.1.1,h.2.1.1,h.2.2.1⟩

def shadow (a b c : V2) := dot2 (b-a) (c-a) / sq2 (b-a)
def altitude (a b c : V2) := a + shadow a b c • (b-a)
def center (a b c : V2) := ((2:ℝ)⁻¹) • (c + altitude a b c)

theorem center_over (ha : Defined K a) (hb : Defined K b) (hc : Defined K c) :
    Defined K (center a b c) := by
  have h : shadow a b c ∈ K :=
    K.div_mem ((hb.sub ha).dot (hc.sub ha)) ((hb.sub ha).dot (hb.sub ha))
  exact (hc.add (ha.add ((hb.sub ha).scale h))).scale (K.inv_mem (by
    rw [← one_add_one_eq_two]; exact K.add_mem K.one_mem K.one_mem))

theorem edge_sq (tri : 0 < turn a b c) : 0 < sq2 (b-a) := by
  by_contra! no
  have e : b = a := by
    simp [sq2,dot2] at no
    ext <;> nlinarith [sq_nonneg (b.1-a.1),sq_nonneg (b.2-a.2)]
  rw [e] at tri
  simp [turn,det] at tri

private theorem mid_test {a c f : V2}
    (h : 0 < sq2 (c-f)) (orth : dot2 (f-a) (c-f) = 0) :
    0 < dot2 (c-a) ((2:ℝ)⁻¹ • (c + f) - a) ∧
    0 < dot2 (a-c) ((2:ℝ)⁻¹ • (c + f) - c) := by
  have nonneg : 0 ≤ sq2 (f-a) := by
    unfold sq2 dot2
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Prod.fst_add,Prod.snd_add] at *
  constructor <;> linarith

set_option maxHeartbeats 750000 in
theorem center_balanced (tri : 0 < turn a b c) (ab : sq2 (c-a) ≤ sq2 (b-a))
    (ba : sq2 (c-b) ≤ sq2 (b-a)) : Balanced a b c (center a b c) := by
  have e := edge_sq tri
  have ca := edge_sq (show 0 < turn c a b by rwa [rotate])
  have cb : 0 < sq2 (c-b) := edge_sq (show 0 < turn b c a by rwa [← rotate])
  let t := shadow a b c
  have t0 : 0 < t := by
    apply div_pos _ e
    simp [sq2,dot2] at *
    linarith
  have t1 : t < 1 := by
    apply (div_lt_one e).mpr
    simp [sq2,dot2] at *
    linarith
  let f := altitude a b c
  let p := center a b c
  have ort : dot2 (b-a) (c-f) = 0 := by
    have k : t * sq2 (b-a) = dot2 (b-a) (c-a) := div_mul_cancel₀ _ e.ne'
    change dot2 (b-a) (c-(a + t • (b-a))) = 0
    simp [dot2,sq2] at *
    linarith only [k]
  have high : 0 < sq2 (c-f) := by
    have tr : 0 < turn a b (a+(c-f)) := by
      change 0 < turn a b (a + (c - (a + t • (b - a))))
      simp [turn,det] at *
      linarith only [tri]
    have h : 0 < sq2 (f-c) := by
      simpa using edge_sq (show 0 < turn (a+(c-f)) a b by rwa [rotate])
    simp [sq2,dot2] at h ⊢
    linarith only [h]
  have fromA := mid_test (a := a) high (by
    have h : dot2 (f-a) (c-f) = t * dot2 (b-a) (c-f) := by
      change dot2 (a + t • (b-a) - a) (c-f) = _
      simp [dot2]; ring
    rw [h,ort,mul_zero])
  have fromB := mid_test (a := b) high (by
    have h : dot2 (f-b) (c-f) = (t-1) * dot2 (b-a) (c-f) := by
      change dot2 (a + t • (b-a) - b) (c-f) = _
      simp [dot2]; ring
    rw [h,ort,mul_zero])
  have posA : 0 < dot2 (b-a) (p-a) := by
    have k : dot2 (b-a) (p-a) = t*sq2 (b-a) + dot2 (b-a) (c-f) / 2 := by
      change dot2 (b-a) ((2:ℝ)⁻¹ • (c + (a + t • (b-a))) - a) =
        t*sq2 (b-a) + dot2 (b-a) (c-(a+t • (b-a))) / 2
      simp [sq2,dot2]; ring
    rw [k,ort,zero_div,add_zero]
    exact mul_pos t0 e
  have posB : 0 < dot2 (a-b) (p-b) := by
    have k : dot2 (a-b) (p-b) = (1-t)*sq2 (b-a) - dot2 (b-a) (c-f) / 2 := by
      change dot2 (a-b) ((2:ℝ)⁻¹ • (c + (a + t • (b-a))) - b) =
        (1-t)*sq2 (b-a) - dot2 (b-a) (c-(a+t • (b-a))) / 2
      simp [sq2,dot2]; ring
    rw [k,ort,zero_div,sub_zero]
    exact mul_pos (sub_pos.mpr t1) e
  refine ⟨⟨?_,posA,posB⟩,⟨?_,fromB.1,fromB.2⟩,⟨?_,fromA.2,fromA.1⟩⟩
  · have eq : turn p a b = turn a b c / 2 := by
      change turn ((2:ℝ)⁻¹ • (c + (a + t • (b-a)))) a b = _
      simp [turn,det]; ring
    exact eq.symm ▸ half_pos tri
  · have eq : turn p b c = (1-t) * turn a b c / 2 := by
      change turn ((2:ℝ)⁻¹ • (c + (a + t • (b-a)))) b c = _
      simp [turn,det]; ring
    exact eq.symm ▸ half_pos (mul_pos (sub_pos.mpr t1) tri)
  · have eq : turn p c a = t * turn a b c / 2 := by
      change turn ((2:ℝ)⁻¹ • (c + (a + t • (b-a)))) c a = _
      simp [turn,det]; ring
    exact eq.symm ▸ half_pos (mul_pos t0 tri)

private theorem backward (a b : V2) : sq2 (a-b) = sq2 (b-a) := by
  simp [sq2,dot2]; ring

theorem balanced_exists (tri : 0 < turn a b c)
    (ha : Defined K a) (hb : Defined K b) (hc : Defined K c) :
    ∃ x, Defined K x ∧ Balanced a b c x := by
  have req := center_balanced tri
  have second := center_balanced (show 0 < turn b c a by rwa [← rotate])
  have third := center_balanced (show 0 < turn c a b by rwa [rotate])
  by_cases h : sq2 (c-a) ≤ sq2 (b-a)
  · by_cases g : sq2 (c-b) ≤ sq2 (b-a)
    · exact ⟨_,center_over ha hb hc,req h g⟩
    · have e := le_of_not_ge g
      rw [backward a b,backward a c] at second
      exact ⟨_,center_over hb hc ha,(second e (h.trans e)).rotate.rotate⟩
  · have e := le_of_not_ge h
    by_cases g : sq2 (c-b) ≤ sq2 (c-a)
    · rw [backward a c,backward b c] at third
      exact ⟨_,center_over hc ha hb,(third g e).rotate⟩
    · have d := le_of_not_ge g
      rw [backward a b,backward a c] at second
      exact ⟨_,center_over hb hc ha,(second (e.trans d) d).rotate.rotate⟩

end VertexDecision.Cell
