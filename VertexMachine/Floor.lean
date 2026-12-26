import VertexMachine.Root
import Bridge.EmitRatSum
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Param
variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ} {p q : A → ℚ}
open Dyadic

open TargetRuntime.BinaryArithmetic

theorem floorFraction (z : ℚ) (h : 0 ≤ z) : z.num.natAbs / z.den = ⌊z⌋₊ := by
  have c (i d : ℕ) (hd : 0 < d) : ⌊(i:ℚ) / d⌋₊ = i / d := by
    apply Nat.floor_eq_iff (by positivity) |>.mpr
    rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor
    · exact_mod_cast Nat.div_mul_le_self i d
    · exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (i / d))
  rw [← c _ _ (Nat.pos_of_ne_zero z.den_nz),SectionC.SourceRounding.nonnegative_fraction _ h]

theorem floorAbs (h : Qval w p) : Qval w fun i => (⌊|p i|⌋₊ : ℚ) := by
  have a := absQ h
  unfold Qval ratWord SectionE.SignedRationalNormalization.encode at a
  obtain ⟨_,l,d⟩ := left (right a)
  obtain ⟨_,r,e⟩ := right (right a)
  refine ⟨_,polyTime_comp Bridge.Emit.Q.cast_poly (Bridge.Emit.div_poly l r),fun i => ?_⟩
  rw [d,e,Bridge.Emit.Q.cast_spec,quotient_value,natBits_value,natBits_value,floorFraction _ (abs_nonneg _)]

theorem floorQ (h : Qval w p) : Zval w fun i => ⌊p i⌋ := by
  have t := floorAbs h
  refine ((negative h).branch ((less t (absQ h)).branch
    (subQ (negQ t) (constant 1)) (negQ t)) t).change fun i => ?_
  simp only [decide_eq_true_eq]

  have a := Nat.floor_le (abs_nonneg (p i))
  have b := Nat.lt_floor_add_one |p i|
  split
  next r =>
    rw [abs_of_neg r] at a b ⊢
    split
    next f =>
      have z : ⌊p i⌋ = -(⌊-p i⌋₊ : ℤ) - 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      simp [z]
    next f =>
      have z : ⌊p i⌋ = -(⌊-p i⌋₊ : ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      simp [z]
  next r =>
    rw [abs_of_nonneg (le_of_not_gt r)]
    rw [abs_of_nonneg (le_of_not_gt r)] at a b
    have z : ⌊p i⌋ = (⌊p i⌋₊ : ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact ⟨a,b⟩)
    simp [z]

theorem markT {k : A → ℕ} {i : ∀ x, Fin (k x)} (h : Len w k) (v : Ix w i)
    (a : Len w m) (b : Qval w q) : Qval w fun x => mark (i x) (m x) (q x) := by
  refine (divQ (addQ (mulQ (floorQ (mulQ b (twoQ a))) (twoQ h)) (castQ v))
    (twoQ (a.add h))).change fun x => ?_
  simp [mark,tag]

theorem sumQ {T : A → Type} {l : ∀ x, List (T x)} {f : ∀ x, T x → ℚ}
    (h : Rows w l fun i j => ratWord (f i j)) : Qval w fun i => ((l i).map (f i)).sum := by
  refine (h.call Bridge.Emit.Q.sum_poly).change fun x => ?_
  simpa only [Bridge.Emit.Q.rationals,List.map_map,Function.comp_def] using
    Bridge.Emit.Q.sum_spec ((l x).map (f x))

end Param
end
end VertexMachine
