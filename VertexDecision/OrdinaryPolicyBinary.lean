import VertexDecision.OrdinaryPolicySurface
import VertexDecision.OpenRead
import VertexDecision.OpenBinary

namespace VertexDecision.OrdinaryPolicy
open Trace.Build Flare FrameRecover FrameInvariant Variants PolicyPrint

theorem surface_table (t : Table) (ok : t.valid) :
    Geometric t surface ↔ t.hasNoncrossing := by
  have h := table_sphere t ok
  obtain ⟨D,d,c⟩ := has_frame h
  have ⟨P,q,_⟩ := ok
  obtain ⟨z,_⟩ := q.read_ok
  rw [Table.hasNoncrossing_iff ok z,includes_eq]
  exact ⟨fun ⟨_,_,k,w⟩ => to_opens k h w,fun w => ⟨D,d,c,from_opens c h w⟩⟩

def policy (enforce : Bool) := if enforce then surface else weakest

theorem on_input {x : Binary.Word} (ok : Binary.valid x) (enforce : Bool) :
    Geometric (Binary.surface x) (policy enforce) ↔
      if enforce then Binary.hasNoncrossing x else Binary.unfolds x := by
  obtain ⟨t,rfl,u⟩ := ok
  rw [Binary.surface_ok,Binary.table_unfolds,Binary.table_opens]
  cases enforce
  · exact weakest_table t u
  exact surface_table t u

set_option maxHeartbeats 560000 in
theorem binary :
    ∃ (a : Atlas.Data) (h : a.Agrees) (d : Trace.Build.Constants), ∀ x,
      let y := Binary.translate h d x
      Binary.Bounds d x y ∧
      ∀ b, (Binary.sat x ↔ Geometric (Binary.surface y.1) (policy b)) ∧
        (FrameRecover.print y.1 (policy b)).length ≤ outputBound y.1.length ∧
        (Binary.sat x ↔ Binary.sat (FrameRecover.print y.1 (policy b))) := by
  obtain ⟨a,h,d,g⟩ := Binary.noncrossing_hardness
  refine ⟨a,h,d,fun x => ?_⟩
  obtain ⟨bounds,linked⟩ := g x
  have ok := Binary.valid_of_restricted bounds.promise
  refine ⟨bounds,fun b => ?_⟩
  have yes := (on_input ok b).symm
  have eq : Binary.sat x ↔ Geometric (Binary.surface (Binary.translate h d x).1) (policy b) := by
    apply Iff.trans _ yes
    cases b
    · exact bounds.answer
    exact linked
  have r := FrameInvariant.reduction ok (policy b)
  exact ⟨eq,r.2.1,eq.trans r.2.2.symm⟩

end VertexDecision.OrdinaryPolicy
