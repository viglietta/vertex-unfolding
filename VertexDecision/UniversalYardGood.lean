import VertexDecision.UniversalYardPanel

noncomputable section
namespace VertexDecision.Universal.Yard
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (unit rate Parts Address LeadsOf)
open Fabric.Wide (Profiles)
open Travel (Profile Broad)
open SocketBlock (Piece)
open Wire (Sheet route)
open TileTime (stations)
open Ten.End (Range)
open scoped Classical
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 6000
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {d δ : ℝ} {a : Brace.Job Q} {up b : Bool} {i j : Bar.Node} {x : XY}

open Fabric.Wide (item origin menu charge atJob localPins)
variable {large : 10^9 ≤ u} {big : 40000 ≤ L}
    {g : Profiles (stations h Q large big)}

theorem covered (ok : Agrees g) (a : Brace.Job Q) (z : Piece)
    (e : Decor.socketLink z = false) :
    Good a h z (Fabric.Wide.part big (stations h Q large big) (a.pack h z)).origin
      (item big (stations h Q large big) g (a.pack h z)) := by
  have n : ¬ Decor.active (a.pack h z) = true := Bool.eq_false_iff.mp e
  erw [Good,item,dite_eq_right n,Fabric.Wide.adjust_width,Fabric.Wide.adjust_limit,
    Fabric.Wide.adjust_can,Fabric.Wide.part,Fabric.Wide.sheet,dite_eq_right n]
  exact agreed ok a z e

theorem rear (ok : Agrees g) (a : Brace.Job Q) (up : Bool) (i : Bar.Node)
    (w : (a.tile h up i,a.pin u up i) ∈ Exclusive.slots (route u h Q).board.pins) :
    let s := stations h Q large big
    Broad (item big s g (a.tile h up i)) (origin big s (a.tile h up i) (a.pin u up i)) ∧
    (menu big s g).accepts (a.tile h up i) (a.pin u up i) := by
  by_cases e : Decor.active (a.tile h up i) = true
  · exact Fabric.Wide.occupied big _ g e _ w
  have f := covered ok a (.rack up i) (Bool.eq_false_iff.mpr e)
  exact ⟨⟨f.1,f.2.1⟩,f.2.2.1⟩

theorem front (ok : Agrees g) (a : Brace.Job Q) (up : Bool) (i : Bar.Node)
    (d : i ≠ .stem)
    (w : (a.tile h up (Bar.parent i),a.pin u up i) ∈ Exclusive.slots (route u h Q).board.pins) :
    let s := stations h Q large big
    Broad (item big s g (a.tile h up (Bar.parent i)))
      (origin big s (a.tile h up (Bar.parent i)) (a.pin u up i)) := by
  by_cases e : Decor.active (a.tile h up (Bar.parent i)) = true
  · exact (Fabric.Wide.occupied big _ g e _ w).1
  have f := covered ok a (.rack up (Bar.parent i)) (Bool.eq_false_iff.mpr e)
  exact ⟨f.1,f.2.2.2.1 i d rfl⟩

end VertexDecision.Universal.Yard

