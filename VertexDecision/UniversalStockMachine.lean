import VertexDecision.UniversalStockPose
import VertexDecision.UniversalReferenceMachine

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Printer
open Trace.Build

theorem linked_iff (x : Word) {L : ℚ} (h : 40000 ≤ L) :
    (∃ v, (Binary.parse x).2.eval v) ↔ ∃ N, (supply x).linked L N := by
  refine ⟨fun s => ?_,linked x h⟩
  obtain ⟨N,u⟩ := (exact x).mp s
  exact ⟨N,Stock.Built.assemble h u⟩

def span (x : Word) : ℚ := 10000 * ((supply x).height + 1 : ℚ)

theorem spanT : Qval id span := by
  have t : Len id (fun x => (supply x).height) := Data.heightT.via supply supplyT
  have b := readBNat (n:=fun x => (supply x).height) (emitNat t)
  exact mulQ (Param.constant 10000) (addQ b (Param.constant 1))

theorem ample (x : Word) : 40000 ≤ span x := by
  have p : 3 ≤ (supply x).height := by
    rw [Data.exactHeight,Board.limit,budget,RealSystem.Distance.precision]
    omega
  have h : (3:ℚ) ≤ (supply x).height := by exact_mod_cast p
  unfold span
  linarith

theorem linked_machine :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = print x (span x) ∧ (supply x).D.graph.Tree ∧
      (∀ i, ((supply x).D.corners i).length ≤ 7) ∧
      Data.Guarantee (span x) (supply x).height ∧
      ((∃ v, (Binary.parse x).2.eval v) ↔ ∃ N, (supply x).linked (span x) N) := by
  obtain ⟨M,c,k,r⟩ := machine spanT ample
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,s,q,g,_⟩ := r x
  exact ⟨t,y,v,s,q,g,short x,Data.all_sizes _ (ample x) _,linked_iff x (ample x)⟩

end VertexDecision.Universal.Printer
