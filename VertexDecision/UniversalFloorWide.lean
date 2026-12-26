import VertexDecision.UniversalFloorRows
import VertexDecision.UniversalFlipSphere
import VertexDecision.UniversalSupply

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

open Lattice.Time.SourceTable (grid pos big)

def reverseAt (x : Word) : Plates x → Bool := Imprint.bit (data x) (supply x).height

def Strict (x : Word) (C : (assembly x).Flag → P2) :=
  let A := (assembly x).pins
  ∃ z, (A.reorient (reverseAt x)).Clean (real2 ∘ A.reprint (reverseAt x) C) z

theorem strict_of_eval (x : Word) {C : (assembly x).Flag → P2} (fit : (assembly x).Scaled (real2 ∘ C))
    (yes : ∃ v, (Binary.parse x).2.eval v) : Strict x C := by
  obtain ⟨D,M,tr⟩ := (Supply.routing (Binary.parse x).2).mp yes
  obtain ⟨α,δ,_,ok,_⟩ := Ten.Opening.four_rows (supply x).height
    (L:=(Printer.span x:ℝ)) (by exact_mod_cast ample x) (show (0:ℝ) < 1 by norm_num)
  have len : Awning.Short (supply x).height (Printer.span x) :=
    Awning.short _ (by simp [Printer.span])
  obtain ⟨G,a,b⟩ := Floor.arrange (big x) (ample x) tr ok len
  exact Imprint.open_all (root:=(Printer.reaches x).choose) (t:=Printer.tree x)
    (c:=unique_slots x) (big:=ample x) (s:=data x)
    (a.numbered (p:=sourceOrder x) (t:=Printer.tree x) (c:=unique_slots x) (f:=select x) (selected x)) ok.toDecorated
    (b.numbered (p:=sourceOrder x) (t:=Printer.tree x) (c:=unique_slots x) (f:=select x) (selected x)) fit

end VertexDecision.Universal.Fabric.Wide
