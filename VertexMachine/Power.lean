import VertexMachine.Project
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

theorem natPower {z : A → ℕ} (h : Fast w fun i => natBits (z i)) (t : Len w n) :
    Fast w fun i => natBits (z i ^ n i) := by
  have g : Rows w (fun i => (List.finRange (n i)).map fun _ => z i) (fun _ => natBits) :=
    Rows.map (enum t) (f:=fun i _ => z i) (fun j _ v _ => h.via j v)
  exact (natProduct g).change fun i => by simp [List.map_const']

theorem posPower (h : Qval w p) (b : ∀ i, 0 ≤ p i) (t : Len w n) :
    Qval w fun i => p i ^ n i := by
  have f : Fast w fun x => natBits (p x).num.natAbs := left (right h)
  have r := castBits (natPower f t)
  have s := castBits (natPower (denBits h) t)
  refine (divQ r s).change fun i => ?_
  simp only [Nat.cast_pow,← div_pow,SectionC.SourceRounding.nonnegative_fraction (p i) (b i)]

theorem signedPower (t : Len w n) : Qval w fun i => (-1:ℚ) ^ n i := by
  apply iterateFor (value:=fun _ i => ratWord ((-1:ℚ)^i)) t
    (Fast.const (ratWord 1 ++ ratWord (-1))) (Fast.const _)
  · intro x i _
    rcases neg_one_pow_eq_or ℚ (i+1) with e|e <;> rw [e,List.length_append] <;> omega
  intro B v j k _ _ e
  refine (negQ (p:=fun x => (-1:ℚ)^(k x)) e).change fun x => ?_
  simp [pow_succ]

theorem powerT (h : Qval w p) (t : Len w n) :
    Qval w fun i => p i ^ n i := by
  have b := posPower (absQ h) (fun _ => abs_nonneg _) t
  refine ((negative h).branch (mulQ (signedPower t) b) b).change fun i => ?_
  simp only [decide_eq_true_eq]
  split
  next r => simp [abs_of_neg r,← mul_pow]
  next r => simp [abs_of_nonneg (le_of_not_gt r)]

end Param
end
end VertexMachine
