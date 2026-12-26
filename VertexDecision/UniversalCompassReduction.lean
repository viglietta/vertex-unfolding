import VertexDecision.UniversalCompassGenerate

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.Compass
open Cap Cap.Pins Tilt VertexDecision.Dyadic
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Fabric Shear
open WideTime (source name label uprightT Tested)
attribute [local instance] Wide.closedInhab Wide.closedInhabPlates

theorem starting (x : Word) :
    ∃ P : (Wide.upright x).Ancestry, P.root = (Wide.upright x).owner (Wide.upright x).root ∧
      ∃ V z, Prototype P V z ∧ (Wide.upright x).Same (marked x) V := by
  obtain ⟨P,C,w,f,fit,p⟩ := Wide.prepared_space x
  refine ⟨P,f,_,_,p,?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  change i = j at eq
  subst j
  exact ((Wide.assembly x).pins.reprint_sq _ _ (x:=⟨i,a⟩) (y:=⟨i,b⟩) rfl).trans
    ((fit i a b).trans (marked_scaled x i a b).symm)

theorem begins (x : Word) (y : Wide.solved x) :
    ∃ g t, (Wide.upright x).Clean (real2 ∘ marked x) g ∧ StripCore.South (Wide.upright x) g t := by
  obtain ⟨g,h,k⟩ := Wide.ready_walls x (plate_scaled x) y
  exact ⟨g,_,h,k⟩

theorem construct :
    ∃ out : Word → Word, Fast id out ∧ ∀ x, Tested (out x) 12 (Wide.solved x) :=
  generate (a:=Wide.upright) (C:=marked) (task:=Wide.solved) uprightT markedT starting
    marked_rows marked_paper Wide.sizes Wide.private_start begins

theorem reduction :
    ∃ out : Word → Word, PolyTime out ∧ ∀ x, Tested (out x) 12 (Binary.sat x) := by
  obtain ⟨o,⟨out,h,e⟩,g⟩ := construct
  refine ⟨out,h,fun x => ?_⟩
  rw [show out x = o x from e x,Binary.sat_iff x]
  exact g x

end VertexDecision.Universal.Compass
