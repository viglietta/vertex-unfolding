import VertexDecision.UniversalSouthRoot

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} {C : R → P2} {w : U → ℝ}
    {P : A.Ancestry}


open Cap.Outline

theorem Prototype.platform [Fintype U] [Fintype K] [Fintype R] (t : Prototype P C w)
    (root : P.root = A.owner A.root) :
    ∃ c : A.StripCore, A.congruent (real2 ∘ C) (outlineFloor c.p) ∧
      c.Opening (StripCore.margin A (real2 ∘ C)) := by
  obtain ⟨M,F,up,m,rise,_⟩ := t.ascending root
  obtain ⟨c,d,_,e,_,_,v⟩ := StripCore.prepare up (StripCore.margin A (real2 ∘ C)) rise
  refine ⟨c,?_,v⟩
  rw [e]
  exact m d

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

open DiskSection Cap.Outline

def solved (x : Word) := ∃ v, (Binary.parse x).2.eval v

theorem signed_paper (x : Word) {C : (assembly x).Flag → P2}
    (fit : (assembly x).Scaled (real2 ∘ C)) :
    (upright x).Paper (drawing x C) ↔ solved x := by
  refine ⟨?_,fun y => ?_⟩
  · rintro ⟨z,g⟩
    have p : ((assembly x).pins.reorient (reverseAt x)).Paper (drawing x C) :=
      ⟨z,g.rigid,g.apart,g.pin⟩
    exact ((tight x fit).2.mp (((assembly x).print_iff fit).mp
      (((assembly x).pins.reprint_paper (reverseAt x) C).mp p)))
  obtain ⟨q,h,_⟩ := ready_walls x fit y
  exact ⟨q,h.copy⟩

theorem sizes (x : Word) (i : Plates x) : Flags.mass ((upright x).plates.uses i) ≤ 12 :=
  ((assembly x).sides i).trans (small x i)

structure Platform (x : Word) (c : (upright x).StripCore) (C : (assembly x).Flag → P2) : Prop where
  measure : (assembly x).Scaled (real2 ∘ C)
  metric : (upright x).congruent (drawing x C) (outlineFloor c.p)
  access : c.Opening (StripCore.margin (upright x) (drawing x C))

theorem platform (x : Word) : ∃ c C, Platform x c C := by
  obtain ⟨P,C,w,f,fit,t⟩ := prepared_space x
  obtain ⟨c,metric,access⟩ := t.platform f
  exact ⟨c,C,fit,metric,access⟩

end VertexDecision.Universal.Fabric.Wide
