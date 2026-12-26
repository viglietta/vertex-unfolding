import VertexDecision.UniversalFabricRack

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Tines
open Opening (fork fork_nonneg Roof)
open Narrow (signX)

variable {L : ℝ} {T : Pose}

theorem supports (big : 40000 ≤ L) (side : Bool) (i : Fin 10) :
    let z := Fork.tile L i
    11/20/L*|z.2-35/4| ≤ 35/4-signX side z.1 ∧
      -9/20/L ≤ 17/20/L*(z.2-35/4) + (35/4-signX side z.1) := by
  intro z
  have a := fork_nonneg big (if side then 7 else 5) i
  have b := fork_nonneg big (if side then 8 else 4) i
  have c := fork_nonneg big (if side then 9 else 3) i
  unfold z
  cases side <;> norm_num [Fork.score,Fork.plane,dot2,signX,div_eq_mul_inv] at a b c ⊢ <;>
    constructor
  all_goals first | linarith only [c] |
    (rcases le_total (Fork.tile L i).2 (35/4) with h|h
     · rw [abs_of_nonpos (sub_nonpos.mpr h)]
       linarith only [b]
     rw [abs_of_nonneg (sub_nonneg.mpr h)]
     linarith only [a])

theorem child_roof (big : 40000 ≤ L) (side : Bool) : Roof L (child side L ⁻¹' fork L) := by
  have p : 0 < L := by linarith
  have at_vertex {z : V2} (h : z ∈ child side L ⁻¹' fork L) :
      11/20/L*|z.1| ≤ z.2 ∧ -9/20 ≤ 17/20/L*z.1 + z.2 := by
    obtain ⟨i,hi⟩ := h
    let w := Fork.tile L i
    have x : z.1 = L * (w.2-35/4) := by
      have u : L*w.2 = 35/4*L + z.1 := congrArg Prod.snd hi
      linarith
    have y : z.2 = L * (35/4-signX side w.1) := by
      have u : L*w.1 = signX side (35/4*L-z.2) := congrArg Prod.fst hi
      cases side <;> simp [signX] at u ⊢ <;> linarith
    obtain ⟨a,b⟩ := supports big side i
    rw [x,y,abs_mul,abs_of_pos p]
    constructor
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left a p.le
    rw [mul_left_comm (17/20/L),← mul_add,← div_le_iff₀' p]
    exact b
  constructor
  · exact ⟨if side then 8 else 5,by cases side <;> ext <;>
      norm_num [child,signX,Fork.tile,Fork.vertex] <;> ring⟩
  · exact fun _ h => (at_vertex h).1
  exact fun _ h => (at_vertex h).2

def seat (T : Pose) (L : ℝ) (j : Option Bool) :=
  embed (transform T j) (point T L (pin j)) (factor L)

theorem roof (T : Pose) (big : 40000 ≤ L) (j : Option Bool) :
    Roof L (seat T L j ⁻¹' shape T L) := by
  let f := embed T 0 (factor L)
  have mapped : shape T L = f '' fork L := by
    rw [Opening.fork,← Set.range_comp]
    apply congrArg Set.range
    funext i
    have p : 0 < L := by linarith
    ext <;> simp [f,embed,factor,Lock.place,point] <;> field_simp
  have inj : Function.Injective f := unique (factor_pos big)
  rw [mapped]
  cases j
  · have e : seat T L none = f := by
      change embed T (point T L (pin none)) (factor L) = f
      rw [show point T L (pin none) = 0 by simp [point,pin,embed,Fork.tile,Fork.vertex,Lock.place]]
    rw [e,Set.preimage_image_eq _ inj]
    exact Opening.fork_roof big
  next s =>
    have e : seat T L (some s) = f ∘ child s L := funext (branch big T s)
    rw [e,Set.preimage_comp,Set.preimage_image_eq _ inj]
    exact child_roof big s

theorem simultaneous (T : Pose) (big : 40000 ≤ L) (j : Option Bool) :
    Roof L (seat T L j ⁻¹' shape T L) ∧ Slim (seat T L j ⁻¹' base T L) L :=
  ⟨roof T big j,accepts big T j⟩

end Tines
end VertexDecision.Universal.Fabric

