import VertexDecision.UniversalShearMetric
import VertexDecision.UniversalSouthPlatform

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.Shear
open Flare Cap Cap.Pins Tilt Fabric
open WideTime (Folio actual actual_eq label name source uprightT)
open Printer
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false
attribute [local instance] Wide.closedInhab Wide.closedInhabPlates

theorem ratioT : Qval id fun x => ratio (Printer.span x) :=
  divQ (constant 1) (mulQ (constant 10) Printer.spanT)

theorem amountT :
    Maps id (fun x => label (source true x)) (fun _ => ratWord) amount := by
  constructor
  intro B v j i g k
  have h := ((Decor.Time.postsT Stamp.jobT).via j g).backward
    (i:=fun x => (Stamp.job (j x)).postIndex (i x)) k
  have l : Fast v fun x => (Stamp.job (j x)).postName (i x) :=
    h.change fun x => congrArg (Stamp.job (j x)).postName
      ((Stamp.job (j x)).postIndex.symm_apply_apply (i x))
  apply bySum (i:=i) (c:=fun _ => VertexMachine.key) (d:=fun x => (Stamp.job (j x)).branchName)
    (f:=fun x p => ratWord (amount (j x) p)) l
  · intro T u m a _ _
    exact constant 1
  intro T u m a b _
  exact (ratioT.via j g).via m b

theorem plateT :
    Maps id (fun x => name (source true x)) (fun _ => xy) plate := by
  constructor
  intro B v j i g k
  have u := amountT.call j (fun x => (i x).1) g (left k)
  have p := xyT (a:=fun x => actual (source true (j x)) (i x).1 (i x).2) (right k)
  exact (mulQ u p.x).pair (mulQ u p.y)

theorem markedT :
    Maps id (fun x => name (source true x)) (fun _ => xy) marked := by
  constructor
  intro B v j i g k
  have b : Bit v fun x => Wide.reverseAt (j x) (i x).1 :=
    (WideTime.chosenT true).call j (fun x => (i x).1) g (left k)
  exact WideTime.mirrorT b (plateT.call j i g k)

theorem marked_paper (x : Word) :
    (Wide.upright x).Paper (real2 ∘ marked x) ↔ Wide.solved x :=
  Wide.signed_paper x (plate_scaled x)

theorem marked_cost :
    ∃ n, Len id n ∧ ∀ i x, SmallRat2 (n i) (real2 (marked i x)) :=
  priceT uprightT.everyFlag markedT

end VertexDecision.Universal.Shear
