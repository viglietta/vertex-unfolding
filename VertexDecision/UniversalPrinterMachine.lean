import VertexDecision.UniversalPrinterSound
import VertexDecision.UniversalRunVerified

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board
open VertexDecision.Scan

namespace VertexDecision.Universal.Printer
open VertexDecision.Universal.Lattice Lattice.Time Trace Trace.Build Wire
open VertexDecision.Array (Equation)
noncomputable section
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {hu : ∀ x, 0 < u x} {i j n m : A → ℕ} {x y : A → XY}
  {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

open Lattice.Time.SourceTable
open Relation

def sourceOrder (x : Word) :=
  order (SourceTable.scale x) (pos x) (SourceTable.grid x).equations

def supply (x : Word) := (sourceOrder x).data

theorem supplyT : Fast id fun x => (supply x).code :=
  dataT (combinedT Source.generateT pos scaleT)

def Reach (a : UniversalRun.Data) := ∃ r, ∀ i, ReflTransGen a.D.adj r i

theorem PrintOrder.reach {F : Type} [Fintype F] [DecidableEq F] {D : Board F}
    (p : PrintOrder D) {a : F} (h : ∀ i, ReflTransGen D.adj a i) : Reach p.data :=
  ⟨_,p.connected h⟩

theorem reaches (x : Word) : Reach (supply x) :=
  (sourceOrder x).reach ((route (SourceTable.scale x) (pos x)
    (SourceTable.grid x).equations).conn (big x))

theorem tree (x : Word) : (supply x).D.graph.Tree := by
  let u := SourceTable.scale x
  let Q := (SourceTable.grid x).equations
  apply (sourceOrder x).tree ((route u (pos x) Q).conn (big x))
  change (route u (pos x) Q).board.pins.length + 1 =
    Fintype.card (Frame u (pos x) Q ⊕ Lattice.Parts Q)
  rw [Lattice.Route.pins,Fintype.card_sum]
  have a := Wire.count u (pos x) Q
  have b := lead_count u (pos x) Q
  omega

theorem sound (x : Word) {N : Fin (supply x).n → Motion} (h : (supply x).D.rigid N) :
    ∃ v, (Binary.parse x).2.eval v :=
  Wire.extract (Binary.parse x).2 (pos x) (big x) ((sourceOrder x).transfer h)

theorem linked (x : Word) {L : ℚ} (large : 40000 ≤ L) (h : ∃ M, (supply x).linked L M) :
    ∃ v, (Binary.parse x).2.eval v := by
  obtain ⟨r,c⟩ := reaches x
  obtain ⟨N,k⟩ := (supply x).snaps L large r c h
  exact sound x k

theorem mounted (x : Word) {U K R : Type} {A : Cap.Pins U K R} {C : R → Flare.V2} {k : ℝ}
    (e : Mount (supply x).D A C k (supply x).height) (h : A.Paper C) :
    ∃ v, (Binary.parse x).2.eval v := by
  obtain ⟨r,c⟩ := reaches x
  obtain ⟨N,p⟩ := (supply x).sound c e h
  exact sound x p

def print (x : Word) (L : ℚ) := pairWords (supply x).code ((supply x).jobs L)

theorem printT {L : Word → ℚ} (h : Qval id L) :
    Fast id fun x => print x (L x) := supplyT.pair (Data.jobsT supplyT h)

theorem machine {L : Word → ℚ} (h : Qval id L) (large : ∀ x, 40000 ≤ L x) :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = print x (L x) ∧ (supply x).D.graph.Tree ∧
      ((∃ N, (supply x).linked (L x) N) → ∃ v, (Binary.parse x).2.eval v) := by
  obtain ⟨M,c,k,r⟩ := singleTape (printT h)
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,s,q⟩ := r x
  exact ⟨t,y,v,s,q x rfl,tree x,linked x (large x)⟩

end
end VertexDecision.Universal.Printer
