import VertexDecision.UniversalWideTimeEntry

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


def measure (U R : Type) [Fintype U] [Fintype R] := Fintype.card U + Fintype.card R + 27

omit [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] in
theorem measureT (s : PinsTime w pU pK e a r k) :
    Len w fun x => measure (U x) (R x) :=
  (s.count.add s.flags.count).add (Len.const 27)

section
open Cap.Outline Cap.Pins
open scoped Classical
attribute [-instance] Fintype.decidableMemRangeFintype
variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]
    {A : Pins U K R}

theorem measured_width (U R : Type) [Fintype U] [Fintype R] :
    Fintype.card U + 3 ≤ 4*measure U R ∧ Fintype.card R + 27 ≤ 45*measure U R := by
  unfold measure
  omega

attribute [local instance] Scan.diskDE Scan.edgeDE
attribute [local instance 2000] Scan.ordWalls Scan.ordDisks
open Cap.Patch

variable [DecidableEq R] [DecidableEq U] [DecidableEq K]
    (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    {task : Prop} {n b : ℕ} {C M : R → Tilt.P2} {F : U → Tilt.P2} {w : U → ℝ}


theorem issued (data : A.RawData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (up : (A.solid M F 0 (A.point A.plates.start)).2.2 < (A.solid M F 0 (A.point A.root)).2.2) :
    ∃ h : Roster A (Redrawn.Scan.printed A r k C M F n b) task,
      h.order = (Redrawn.Scan.roof A r k C M F n b (Redrawn.Scan.marks A r k)).order ∧
      A.congruent (Tilt.real2 ∘ C) (outlineFloor h.core.p) ∧
      h.core.Opening (StripCore.margin A (Tilt.real2 ∘ C)) := by
  obtain ⟨z,h⟩ := prepareRoster r k data capacity
  exact ⟨z,h,Roster.gate r k data capacity z up⟩

end

end VertexDecision.Universal.WideTime
