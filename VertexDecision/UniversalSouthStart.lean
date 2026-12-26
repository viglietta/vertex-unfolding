import VertexDecision.UniversalSouthLayout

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

def rankSouth {n m : ℕ} {Q : Fin m → VertexDecision.Array.Equation (Fin n)}
    {u : ℤ} {h : 0 < u} (p : PrintOrder (Wire.route u h Q).board) :
    Decor.Face p.data.D p.data.height := .inl (p.rank (South.start h Q))

def southern (x : Word) := rankSouth (sourceOrder x)

theorem edge (x : Word) : South.Side (assembly x) (southern x) (reverseAt x) :=
  South.launch (p:=sourceOrder x) (S:=TileTime.configured x) (root:=(Printer.reaches x).choose)
    (t:=Printer.tree x) (c:=unique_slots x) (z:=Decor.printed x) (mode:=selected x)
    (big:=ample x) (d:=(supply x).height) (f:=select x)

theorem start_clear (x : Word) {C : (assembly x).Flag → P2} (fit : (assembly x).Scaled (real2 ∘ C))
    (yes : ∃ v, (Binary.parse x).2.eval v) :
    let A := (assembly x).pins
    ∃ q, (A.reorient (reverseAt x)).Clean (real2 ∘ A.reprint (reverseAt x) C) q ∧
      (edge x).Ready q := by
  obtain ⟨D,M,tr⟩ := (Supply.routing (Binary.parse x).2).mp yes
  obtain ⟨α,δ,_,ok,_⟩ := Ten.Opening.four_rows (supply x).height
    (L:=(Printer.span x:ℝ)) (by exact_mod_cast ample x) (show (0:ℝ) < 1 by norm_num)
  have len : Awning.Short (supply x).height (Printer.span x) :=
    Awning.short _ (by simp [Printer.span])
  obtain ⟨G,a,b,r,p,k⟩ := South.elevated (big x) (ample x) tr ok len
  let _ : Nonempty (Fin (sourceOrder x).data.n) := ⟨(Printer.reaches x).choose⟩
  exact South.show_side (p:=sourceOrder x) (S:=TileTime.configured x) (root:=(Printer.reaches x).choose)
    (t:=Printer.tree x) (c:=unique_slots x) (z:=Decor.printed x) (mode:=selected x)
    (big:=ample x) (d:=(supply x).height) (f:=select x) a b r p k ok tr.small fit

end VertexDecision.Universal.Fabric.Wide
