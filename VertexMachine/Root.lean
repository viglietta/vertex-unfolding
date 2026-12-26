import VertexMachine.Parameters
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
variable {A : Type} {w : A → Word} {n m : A → ℕ} {p q : A → ℚ}

open SectionC.SourceRounding
theorem root_agrees (y : ℚ) (u : ℕ) :
    floorSqrt (max 0 y) u = Dyadic.root u y := by
  have e (z : ℚ) (p : 0 ≤ z) : floorSqrt z u = Dyadic.root u z := by
    rw [floorSqrt_literal,Dyadic.root]
    have a : z * (2^u)^2 = ((z.num.natAbs <<< (2*u) : ℕ):ℚ) / (z.den:ℚ) := by
      rw [Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat, Nat.mul_comm 2 u,
        pow_mul, mul_div_right_comm, nonnegative_fraction z p]
    have c (i d : ℕ) (hd : 0 < d) : ⌊(i:ℚ) / d⌋₊ = i / d := by
      apply Nat.floor_eq_iff (by positivity) |>.mpr
      rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
      constructor
      · exact_mod_cast Nat.div_mul_le_self i d
      · exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (i / d))
    rw [a,c _ _ (Nat.pos_of_ne_zero z.den_nz)]
  rcases le_total 0 y with h | h
  · rw [max_eq_right h]
    exact e _ h
  rw [max_eq_left h,e _ le_rfl,Dyadic.root,Dyadic.root,
    Nat.floor_eq_zero.mpr ((mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).trans_lt zero_lt_one)]
  simp

theorem rootT (k : Len w n) (a : Qval w p) :
    Qval w fun i => Dyadic.root (n i) (p i) := by
  obtain ⟨g,s,d⟩ := maxQ (constant 0) a
  obtain ⟨f,t,e⟩ := k
  refine ⟨_,Bridge.Emit.Q.round_poly s t,fun i => ?_⟩
  simp only [d,e,Bridge.Emit.Q.round_spec,root_agrees,rep,List.length_replicate]

theorem absQ (a : Qval w p) : Qval w fun i => |p i| :=
  (maxQ a (negQ a)).change fun _ => by simp only [abs_eq_max_neg]

theorem recInvT (k : Len w n) (a : Qval w p) :
    Qval w fun i => Dyadic.recInv (n i) (p i) :=
  ((less (absQ a) (tolQ (k.add (Len.const 1)))).branch (constant 0) (inverseQ a)).change
    fun x => by simp only [Dyadic.recInv,decide_eq_true_eq];split <;> rfl

theorem len_budget (a : Len w n) (k : ℕ) :
    Len w fun x => SmallRoot.budget (n x) k := by
  have r := ((Len.const (2+4*k)).add (((Len.const k).mul (a.add (Len.const 1))).mul
    (Len.const (2*k+1))))
  exact r.add r

end Param
end
end VertexMachine
