import VertexDecision.UniversalAwningPhysical


noncomputable section
namespace VertexDecision.Universal.Awning
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit read)
open VertexDecision.Universal.Distance (Block Rail Box)
open Ten.World (Pose)
open Ten.Opening (Roof)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q}
    {x : XY} {p q : Pt} {i k : Sheet u h Q}


open Branches Ten.Opening
variable {d l : ℕ} {r δ : ℝ} {a : ℕ → Turn} {b j : Bool}
    {sense : Sheet u h Q → Bool} {z : V2}

open Brace (Plain Job atPin)
open Fabric.Tines (rack)
variable {y : Bar.Node}

theorem rack_roof (a : Job Q) (big : 40000 ≤ L) (sense : Sheet u h Q → Bool)
    (up : Bool) (t : Plain y) :
    RoofAt sense L (a.tile h up y) (a.regular h big sense up t) := by
  intro k x g z
  change Roof L (embed (Brace.Job.axes h k z (sense k) x)
    (atCorner (Brace.shift u (a.hub u up) up y) (unit u)⁻¹ x) (Fabric.factor L) ⁻¹'
      Regular.outline (1/(10*L)) (a.mask sense up y))
  rcases a.arrives t.minor g with ⟨rfl,rfl⟩|⟨j,l,p,rfl,rfl⟩
  · rw [a.front_view,Brace.Job.pin,Brace.front h]
    apply Regular.clear (by exact_mod_cast big)
    simp [Brace.Job.mask,Brace.mode]
  obtain rfl := Brace.following t l p
  rw [a.back_view,Brace.Job.pin,Brace.back h _ up t]
  apply Regular.clear (by exact_mod_cast big)
  simp [Brace.Job.mask,Brace.mode,(Brace.verified up t).1.symm]

theorem rack_fork (a : Job Q) (big : 40000 ≤ L) (ok : a.Compatible sense) (up : Bool) :
    RoofAt sense L (a.tile h up .fork) (a.fork h big up (!sense (a.tile h up .inlet))) := by
  let flip := !sense (a.tile h up .inlet)
  intro k x g z
  change Roof L (embed (Brace.Job.axes h k z (sense k) x)
    (atCorner (Fabric.Tines.rackShift up flip u (a.hub u up)) (unit u)⁻¹ x)
    (Fabric.factor L) ⁻¹' Lock.Plate.corners (Fabric.Tines.outline (rack up flip) L))
  rw [Fabric.Tines.corners]
  rcases a.arrives (i:=.fork) (by unfold Brace.Minor; decide) g with ⟨rfl,rfl⟩|⟨j,w,p,rfl,rfl⟩
  · change Roof L (embed (Brace.Job.axes h (a.tile h up .inlet) rfl (sense (a.tile h up .inlet))
      (a.pin u up .fork)) _ _ ⁻¹' _)
    erw [a.in_axes h up _ .fork (by decide),Brace.upstream]
    unfold Brace.Job.pin atPin
    erw [Fabric.Tines.rackCorner (L:ℝ) h _ up flip none]
    exact Fabric.Tines.roof _ (by exact_mod_cast big : 40000 ≤ (L:ℝ)) none
  obtain ⟨b,rfl⟩ := Brace.child w p
  rw [a.out_axes,ok,Brace.branch up flip b]
  unfold Brace.Job.pin atPin
  erw [Fabric.Tines.rackCorner (L:ℝ) h _ up flip (some b)]
  exact Fabric.Tines.roof _ (by exact_mod_cast big : 40000 ≤ (L:ℝ)) (some (b ^^ (up ^^ flip)))

def at_rack (a : Job Q) (u : ℤ) (up : Bool) (i : Bar.Node) :=
  read u (a.hub u up) + (1/10000000:ℝ) • realPt (Brace.loc up i)

theorem rack_box (a : Job Q) (big : 40000 ≤ L) (sense : Sheet u h Q → Bool)
    (up : Bool) (t : Plain y) :
    Box (at_rack a u up y) (7/8) (corners (a.regular h big sense up t)) := by
  change Box _ _ ((fun z => z - Brace.shift u (a.hub u up) up y) ''
    Regular.outline (1/(10*L)) (a.mask sense up y))
  rw [Regular.contour]
  rintro _ ⟨_,⟨j,p,rfl⟩,rfl⟩
  change dist (Regular.move j - Brace.shift u (a.hub u up) up y) _ ≤ _
  rw [show Regular.move j - Brace.shift u (a.hub u up) up y = j + at_rack a u up y by
    unfold Regular.move Brace.shift at_rack; abel,dist_add_self_left]
  simpa [dist_zero_right] using bounds
    (Regular.small (by exact_mod_cast big : 40000 ≤ (L:ℝ))) _ j p

theorem rack_fork_box (a : Job Q) (big : 40000 ≤ L) (up flip : Bool) :
    Box (read u (a.hub u up) - (8:ℝ) • (rack up flip).v) (7/8)
      (corners (a.fork h big up flip)) := by
  let T := rack up flip
  let c := read u (a.hub u up) - (8:ℝ) • T.v
  change Box c _ ((fun z => z - Fabric.Tines.rackShift up flip u (a.hub u up)) ''
    Lock.Plate.corners (Fabric.Tines.outline T L))
  rw [Fabric.Tines.corners]
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  change dist (Fabric.Tines.point T L i - Fabric.Tines.rackShift up flip u (a.hub u up)) c ≤ _
  rw [show Fabric.Tines.point T L i - Fabric.Tines.rackShift up flip u (a.hub u up) =
      Lock.place T.u T.v ((Ten.Fork.tile L i).1/10,(Ten.Fork.tile L i).2/10-7/8) + c by
    ext <;> simp [Fabric.Tines.point,Fabric.Tines.rackShift,embed,Lock.place,c,T] <;> ring,
    dist_add_self_left]
  have v := vertices (by exact_mod_cast big : (40000:ℝ) ≤ L) i
  simpa [dist_zero_right,T,rack] using axis_bound (Fabric.Tines.near up) flip false v.1 v.2

end VertexDecision.Universal.Awning

