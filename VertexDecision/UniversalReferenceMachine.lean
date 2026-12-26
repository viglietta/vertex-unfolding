import VertexDecision.UniversalReference
import VertexDecision.UniversalPrinterMachine

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Printer
open VertexDecision.Universal.Lattice.Time.SourceTable Trace Trace.Build
open RealSystem.Distance (accuracy accuracy_pos)
open scoped Classical

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000

def acceptable (a : Data) (ε : ℝ) (M : Fin a.n → Motion) :=
  a.D.layout M ∧ ∀ w ∈ a.D.welds, ∀ i j, |array (M w.2) i j - array (M w.1) i j| ≤ ε

theorem accept {a : Data} {M : Fin a.n → Motion} {ε : ℝ} (p : 0 ≤ ε)
    (k : a.D.rigid M) : acceptable a ε M := by
  refine ⟨k.1,fun w e i j => ?_⟩
  obtain ⟨x,y⟩ := k.2 w e
  simp only [array,x,y,sub_self,abs_zero,p]

theorem exact (x : Word) :
    (∃ v, (Binary.parse x).2.eval v) ↔ ∃ M, (supply x).D.rigid M := by
  constructor
  · intro h
    obtain ⟨M,q⟩ := (Wire.exact_iff (Binary.parse x).2 (pos x) (big x) (fits x)).mp h
    exact ⟨_,(sourceOrder x).forward q⟩
  rintro ⟨M,q⟩
  exact sound x q

theorem tolerant (x : Word) (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ accuracy ((supply x).height+3)) :
    (∃ v, (Binary.parse x).2.eval v) ↔ ∃ M, acceptable (supply x) ε M := by
  rw [exact x]
  constructor
  · rintro ⟨M,k⟩
    exact ⟨M,accept lo k⟩
  rintro ⟨M,k,d⟩
  obtain ⟨v,c⟩ := reaches x
  apply Board.close (supply x).small (supply x).arity c
    ((supply x).exactHeight.ge.trans (Nat.le_add_right _ 3)) k
  exact fun w e i j => (d w e i j).trans hi

theorem PrintOrder.short {F : Type} [Fintype F] [DecidableEq F] {D : Universal.Board F}
    (p : PrintOrder D) (a : ∀ i, (D.corners i).length ≤ 7) (j : Fin p.data.n) :
    (p.data.D.corners j).length ≤ 7 := by
  obtain ⟨i,rfl⟩ := p.rank.surjective j
  rw [p.corners]
  exact a _

theorem short (x : Word) (j : Fin (supply x).n) :
    ((supply x).D.corners j).length ≤ 7 := (sourceOrder x).short Wire.width j

theorem reference_machine :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (supply x).code ∧ (supply x).D.graph.Tree ∧
      (∀ i, ((supply x).D.corners i).length ≤ 7) ∧
      ((∃ v, (Binary.parse x).2.eval v) ↔ ∃ N, (supply x).D.rigid N) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ accuracy ((supply x).height+3) →
        ((∃ v, (Binary.parse x).2.eval v) ↔ ∃ N, acceptable (supply x) ε N)) := by
  obtain ⟨M,c,k,run⟩ := singleTape supplyT
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,s,f⟩ := run x
  exact ⟨t,y,v,s,f x rfl,tree x,short x,exact x,tolerant x⟩

end VertexDecision.Universal.Printer
