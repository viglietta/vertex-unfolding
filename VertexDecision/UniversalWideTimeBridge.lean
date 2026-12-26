import VertexDecision.UniversalRoofRecordTime
import VertexDecision.UniversalWideTimeComplete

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


attribute [local instance] Scan.diskDE Scan.edgeDE
attribute [local instance 2000] Scan.ordWalls Scan.ordDisks
attribute [-instance] Fintype.decidableMemRangeFintype
open Cap.Outline Cap.Pins
open scoped Classical

def finalTable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]
    [DecidableEq U] [DecidableEq K] [DecidableEq R] (A : Pins U K R)
    (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → Tilt.P2) (F : U → Tilt.P2) (n : ℕ) :=
  Binary.table (extension (transcript A r k C M F n (measure U R)))

theorem finalTableT (s : PinsTime w pU pK e a r k)
    {C M : ∀ i, R i → Tilt.P2} {F : ∀ i, U i → Tilt.P2}
    (h : Len w n)
    (c : Maps w e (fun _ => xy) C) (d : Maps w e (fun _ => xy) M)
    (f : Maps w pU (fun _ => xy) F)
    {task : A → Prop} {z : ∀ i, U i → ℝ} {sides : ℕ}
    (data : ∀ x, (a x).RawData (task x) (n x) (C x) (M x) (F x) (z x))
    (up : ∀ x, let p := a x; (p.solid (M x) (F x) 0 (p.point p.plates.start)).2.2 <
        (p.solid (M x) (F x) 0 (p.point p.root)).2.2)
    (plates : ∀ x u, Flags.mass ((a x).plates.uses u) ≤ sides)
    (privateStart : ∀ x i, (a x).pin i ≠ (a x).plates.start)
    (yes : ∀ x, task x → ∃ y t,
      (a x).Clean (Tilt.real2 ∘ C x) y ∧ StripCore.South (a x) y t) :
    let out := fun x => finalTable (a x) (r x) (k x) (C x) (M x) (F x) (n x)
    Fast w out ∧ ∀ x, Tested (out x) sides (task x) := by
  intro out
  have done (x) := Roster.recorded (r x) (k x) (data x) (measured_width (U x) (R x))
    (up x) (plates x) (privateStart x) (yes x)
  exact ⟨transcriptTableT s h (measureT s) c d f (fun x => (done x).1),fun x => (done x).2⟩

theorem bridge (s : PinsTime w pU pK e a r k)
    {C M : ∀ i, R i → Tilt.P2} {F : ∀ i, U i → Tilt.P2}
    (h : Len w n)
    (c : Maps w e (fun _ => xy) C) (d : Maps w e (fun _ => xy) M)
    (f : Maps w pU (fun _ => xy) F)
    {task : A → Prop} {z : ∀ i, U i → ℝ} {sides : ℕ}
    (data : ∀ x, (a x).RawData (task x) (n x) (C x) (M x) (F x) (z x))
    (up : ∀ x, let p := a x; (p.solid (M x) (F x) 0 (p.point p.plates.start)).2.2 <
        (p.solid (M x) (F x) 0 (p.point p.root)).2.2)
    (plates : ∀ x u, Flags.mass ((a x).plates.uses u) ≤ sides)
    (privateStart : ∀ x i, (a x).pin i ≠ (a x).plates.start)
    (yes : ∀ x, task x → ∃ y t,
      (a x).Clean (Tilt.real2 ∘ C x) y ∧ StripCore.South (a x) y t) :
    ∃ out : A → Word, Fast w out ∧ ∀ x, Tested (out x) sides (task x) :=
  ⟨_,finalTableT s h c d f data up plates privateStart yes⟩

end VertexDecision.Universal.WideTime
