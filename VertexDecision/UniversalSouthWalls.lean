import VertexDecision.UniversalSouthPins
import VertexDecision.UniversalRampFront

noncomputable section
namespace VertexDecision.Universal.South
open Flare Tilt Cap UniversalWrite Branches Filter _root_.Topology
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K : Type} {A : Kit U K} {i : U} {b : U → Bool}
    {s : U → Stage} {f : U → V2 → V2} {C : A.Flag → V2}

theorem Side.free {U K : Type} {A : Kit U K} {i : U} {b : U → Bool} (w : Side A i b)
    (hi : ∀ k, A.graph.endAt k = i → (A.joint k).2 = 7/4) (k : K ⊕ K) :
    A.pin k ≠ w.first ∧ A.pin k ≠ w.second := by
  constructor
  · intro e
    have u := hi k (congrArg Sigma.fst e)
    have v : (A.joint k).2 = 0 := congrArg (fun a : A.Flag => a.2.val.2) e
    linarith
  intro e
  have u := hi k (congrArg Sigma.fst e)
  have v : (A.joint k).2 = 7/8 := congrArg (fun a : A.Flag => a.2.val.2) e
  linarith

end VertexDecision.Universal.South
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

theorem reserved (x : Word) (k) :
    (assembly x).pin k ≠ (edge x).first ∧ (assembly x).pin k ≠ (edge x).second := by
  apply (edge x).free _ k
  intro j e
  exact South.attached (p:=sourceOrder x) (S:=TileTime.configured x) (t:=Printer.tree x)
    (c:=unique_slots x) (z:=Decor.printed x) (mode:=selected x) (big:=ample x)
    (d:=(supply x).height) (f:=select x) j e

def upright (x : Word) := ((assembly x).pins.reorient (reverseAt x)).withRoot (edge x).second
  (fun k => (reserved x k).2)

theorem start_eq (x : Word) : (upright x).plates.start = (edge x).first :=
  ((assembly x).pins.reorient (reverseAt x)).along.symm_apply_eq.mpr (edge x).next.symm

theorem private_start (x : Word) (k) : (upright x).pin k ≠ (upright x).plates.start := by
  rw [start_eq]
  exact (reserved x k).1

def drawing (x : Word) (C : (assembly x).Flag → P2) :=
  real2 ∘ (assembly x).pins.reprint (reverseAt x) C

theorem ready_walls (x : Word) {C : (assembly x).Flag → P2}
    (fit : (assembly x).Scaled (real2 ∘ C)) (yes : ∃ v, (Binary.parse x).2.eval v) :
    ∃ q, (upright x).Clean (drawing x C) q ∧ StripCore.South (upright x) q (7/8) := by
  obtain ⟨q,g,e,k⟩ := start_clear x fit yes
  refine ⟨q,⟨g.rigid,g.direct,g.pin,g.joined,g.gap⟩,by norm_num,?_,?_,?_,?_⟩
  · rw [start_eq]
    exact congrArg Prod.fst e
  · rw [start_eq]
    exact congrArg Prod.snd e
  · rw [start_eq]
    exact fun a h => (k a h).1
  intro a h
  exact (k a (fun r => h (by rw [r]; rfl))).2 h

end VertexDecision.Universal.Fabric.Wide
