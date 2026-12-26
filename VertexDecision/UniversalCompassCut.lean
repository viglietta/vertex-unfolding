import VertexDecision.UniversalCompassSample

noncomputable section
namespace VertexDecision.Universal.Compass
open Flare Tilt VertexDecision.Dyadic SmallRoot
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

def cut (p s r c e : ℚ) :=
  Expr.mul (.add (.atom p) (.mul (.atom e) (.sqrt (.atom r))))
    (.inv (.add (.atom s) (.sqrt (.atom c))))

theorem value (p s r c e : ℚ) :
    (cut p s r c e).val = ((p:ℝ)+e*Real.sqrt r)/(s+Real.sqrt c) := by
  simp [cut,Expr.val,div_eq_mul_inv]

def Packed (l : Finset Expr) (a b c : ℚ) :=
  cut a b 0 0 1 ∈ l ∧ cut (-b) a (a*a+b*b-c) c 1 ∈ l ∧ cut (-b) a (a*a+b*b-c) c (-1) ∈ l

def readX (p : P2) (t : ℝ) := (spin t (real2 p)).1

variable {a b c : ℚ} {s t y : ℝ} {l : Finset Expr}

theorem boundary (h : Packed l a b c) (pos : 0 ≤ (c:ℝ))
    (hit : readX (a,b) s = Real.sqrt c) (away : readX (a,b) t ≠ Real.sqrt c) :
    ∃ e ∈ l, e.val = s := by
  have den : 0 < 1+s^2 := by positivity
  simp only [readX,spin,cosine,scale,real2] at hit away
  field_simp at hit
  have p : ((a:ℝ)+Real.sqrt c)*s^2 + 2*b*s + (Real.sqrt c-a) = 0 := by
    linarith only [hit]
  by_cases d : (a:ℝ)+Real.sqrt c = 0
  · rw [d,zero_mul,zero_add] at p
    have ne : (b:ℝ) ≠ 0 := by
      intro z
      rw [z] at p
      have az : (a:ℝ) = 0 := by linarith only [p,d]
      apply away
      rw [az,z]
      simp
      linarith only [az,d]
    refine ⟨_,h.1,?_⟩
    simp only [value,Rat.cast_zero,Rat.cast_one,Real.sqrt_zero,mul_zero,add_zero]
    apply (div_eq_iff ne).mpr
    linarith only [p,d]
  have disc : ((a:ℝ)*a+b*b-c) = (((a:ℝ)+Real.sqrt c)*s+b)^2 := by
    linear_combination -((a:ℝ)+Real.sqrt c)*p + Real.sq_sqrt pos
  rcases le_total 0 (((a:ℝ)+Real.sqrt c)*s+b) with u|u
  · refine ⟨_,h.2.1,?_⟩
    simp only [value,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,Rat.cast_mul,Rat.cast_one,disc,
      Real.sqrt_sq u]
    exact (div_eq_iff d).mpr (by ring)
  refine ⟨_,h.2.2,?_⟩
  simp only [value,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,Rat.cast_mul,Rat.cast_one,disc,
    Real.sqrt_sq_eq_abs,abs_of_nonpos u]
  exact (div_eq_iff d).mpr (by ring)

theorem preserve (ok : clear l t y) (h : Packed l a b c) (pos : 0 ≤ (c:ℝ))
    (test : readX (a,b) t < Real.sqrt c) : readX (a,b) y < Real.sqrt c := by
  by_contra! g
  have cont : Continuous (readX (a,b)) := (spin_cont _).fst
  obtain ⟨s,v,w⟩ := intermediate_value_uIcc (a:=t) (b:=y) cont.continuousOn
    (show Real.sqrt c ∈ Set.uIcc _ _ from Set.mem_uIcc.mpr (.inl ⟨test.le,g⟩))
  obtain ⟨e,d,rfl⟩ := boundary h pos w test.ne
  exact test.ne ((ok e d v) ▸ w)

end VertexDecision.Universal.Compass
