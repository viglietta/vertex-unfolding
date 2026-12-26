import VertexDecision.UniversalExclusiveSocket

noncomputable section
namespace VertexDecision.Universal.Exclusive
open Trace Trace.Build
open VertexDecision.Universal.Lattice (Member station reach arm fortieths)
open VertexDecision.Universal.Wire (seat forkPin barPin)

variable {u : ℤ}

theorem reach_ne (h : 0 < u) : (0,reach u) ≠ (0 : XY) := by
  have a : 1 ≤ u := by omega
  have b : 1 ≤ u^2 := one_le_pow₀ a
  have c : 0 < reach u := by
    unfold reach Lattice.square arm fortieths
    nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg u)]
  exact fun e => c.ne' (congrArg Prod.snd e)

theorem hinge (h : 0 < u) (p : XY) : Clear (Member.block u p).data.pins := by
  have d : Member.diag u ≠ 0 := by
    have g : 0 < Lattice.square u := by unfold Lattice.square; positivity
    exact fun e => g.ne' (congrArg Prod.fst e)
  simp [Clear,slots,ends,Member.block,d,d.symm]

theorem station_ok (h : 0 < u) (z : Slot) (i : Fin 8) (d : Device) :
    Clear (station u h z i d).data.pins := by
  cases d with
  | check => exact List.nodup_nil
  | hinge => exact hinge h _
  | bar => exact socket (SocketBlock.scale_pos (show 0 < u^4 by positivity)) _ _

theorem first (h : 0 < u) (z : Slot) (i : Fin 8) (d : Device)
    (j : Fin (station u h z i d).first.length) :
    ((station u h z i d).first.get j,seat u z i d true (decide (j.val = 1))) ∉
      slots (station u h z i d).data.pins := by
  cases d with
  | check => exact List.not_mem_nil
  | hinge =>
    change Fin 2 at j
    let B := Member.block u (Lattice.firstTip u z)
    change (B.first.get j,forkPin u z true (decide (j.val = 1))) ∉ slots B.data.pins
    fin_cases j <;> simp [B,slots,ends,Member.block,forkPin,reach_ne h]
  | bar t =>
    have k : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst j
    exact free_post (SocketBlock.scale_pos (show 0 < u^4 by positivity)) _ _ false

theorem last (h : 0 < u) (z : Slot) (i : Fin 8) (d : Device)
    (j : Fin (station u h z i d).last.length) :
    ((station u h z i d).last.get j,seat u z i d false (decide (j.val = 1))) ∉
      slots (station u h z i d).data.pins := by
  cases d with
  | check => exact List.not_mem_nil
  | hinge =>
    change Fin 2 at j
    let B := Member.block u (Lattice.firstTip u z)
    change (B.last.get j,forkPin u z false (decide (j.val = 1))) ∉ slots B.data.pins
    fin_cases j <;> simp [B,slots,ends,Member.block,forkPin,reach_ne h]
  | bar t =>
    have k : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst j
    exact free_post (SocketBlock.scale_pos (show 0 < u^4 by positivity)) _ _ true

end VertexDecision.Universal.Exclusive
