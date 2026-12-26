import VertexDecision.UniversalFloorWide

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare

theorem Clean.copy {U K R : Type} {A : Pins U K R} {C g : R → V2} (c : A.Clean C g) :
    A.Copy C g := by
  refine ⟨c.rigid,?_,c.pin⟩
  intro i j ne
  by_cases a : A.graph.Adj i j
  · rcases a with ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact StrictTree.single_interior (c.joined k)
    exact (StrictTree.single_interior (c.joined k)).symm
  exact (c.gap i j ne a).mono interior_subset interior_subset

end VertexDecision.Cap.Pins
end

noncomputable section
namespace VertexDecision.Universal.Fabric.Wide
open Decor
open Flare Trace.Build Ten.World Tilt Branches
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

open Cap.Pins FrameRecover Variants Printer
open Bloom.Search.Binary.Gen Complexity

attribute [local instance] closedInhab closedInhabPlates

theorem paper (x : Word) {C : (assembly x).Flag → P2} (fit : (assembly x).Scaled (real2 ∘ C))
    (strict : Strict x C) : ∃ f, (assembly x).Placed f := by
  obtain ⟨z,clean⟩ := strict
  exact ((assembly x).print_iff fit).mp
    (((assembly x).pins.reprint_paper (reverseAt x) C).mp ⟨z,clean.copy⟩)

theorem tight (x : Word) {C : (assembly x).Flag → P2} (fit : (assembly x).Scaled (real2 ∘ C)) :
    (Strict x C ↔ ∃ v, (Binary.parse x).2.eval v) ∧
    ((∃ f, (assembly x).Placed f) ↔ ∃ v, (Binary.parse x).2.eval v) := by
  have e := strict_of_eval x fit
  exact ⟨⟨fun s => (paper x fit s).elim fun _ q => sound x q,e⟩,
    ⟨fun s => s.elim fun _ q => sound x q,fun s => paper x fit (e s)⟩⟩

end VertexDecision.Universal.Fabric.Wide
