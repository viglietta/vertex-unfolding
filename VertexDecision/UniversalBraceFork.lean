import VertexDecision.UniversalBraceOrdinary

noncomputable section
namespace VertexDecision.Universal.Brace
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Bar.Node
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit)
open Fabric (view course course_step)
open Fabric.Tines (rack rackPoint)
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up : Bool} {i j : Bar.Node} {x c : XY} {L : ℚ}

open Ten.World
open Fabric.Tines (transform frame)
theorem child (w : j ≠ .stem) (p : Bar.parent j = .fork) :
    ∃ b, j = .arm b 0 := by
  cases j with
  | arm b l =>
    by_cases c : l.val = 0
    · exact ⟨b,by rw [show l = 0 from Fin.ext c]⟩
    simp [Bar.parent,c] at p
  | _ => contradiction

theorem upstream (up flip : Bool) :
    view (course_step up .inlet) flip true = rack up (!flip) := by
  cases up <;> cases flip <;> rfl

theorem branch (up flip b : Bool) :
    view (course_step up (.arm b 0)) (b ^^ up) false =
      transform (rack up flip) (some (b ^^ (up ^^ flip))) := by
  cases up <;> cases flip <;> cases b <;> rfl

namespace Job
variable (a : Job Q) {k : Sheet u h Q}

def fork (h : 0 < u) (big : 40000 ≤ L) (up flip : Bool) :
    Fabric.Outline (route u h Q).board u (a.tile h up .fork) where
  rim := Fabric.Tines.outline (rack up flip) L
  origin := Fabric.Tines.rackShift up flip u (a.hub u up)
  rich := Fabric.Tines.perimeter _ (by exact_mod_cast big : (40000:ℝ) ≤ L)
  zero := by
    rw [Fabric.Tines.corners]
    refine ⟨2,?_⟩
    simp [Fabric.Tines.point,embed,Ten.Fork.tile,Ten.Fork.vertex,Lock.place]
  bound := (Fabric.Tines.size _ _).le
  core y hy := by
    rw [a.old] at hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    rw [Fabric.Tines.corners]
    exact Fabric.Tines.rack_base (by exact_mod_cast big : (40000:ℝ) ≤ L) h _ up flip hz
  prior x hx := by
    rw [Fabric.Tines.corners]
    obtain ⟨_,z⟩ := a.old_slot (i:=.fork) (by unfold Minor; decide) hx
    rcases z with ⟨_,rfl⟩|⟨j,w,p,_,rfl⟩
    · unfold pin atPin
      erw [Fabric.Tines.rackCorner (L:ℝ) h _ up flip none]
      exact Set.mem_range_self _
    obtain ⟨b,rfl⟩ := child w p
    unfold pin atPin
    erw [Fabric.Tines.rackCorner (L:ℝ) h _ up flip (some b)]
    exact Set.mem_range_self _

def Compatible (sense : Sheet u h Q → Bool) :=
  ∀ up b, sense (a.tile h up (.arm b 0)) = (b ^^ up)

theorem fork_fit (big : 40000 ≤ L) {sense : Sheet u h Q → Bool} (ok : a.Compatible sense)
    (up : Bool) :
    Regular.fitsAt sense L (a.tile h up .fork) (a.fork h big up (!sense (a.tile h up .inlet))) := by
  let flip := !sense (a.tile h up .inlet)
  intro k x g z
  change ∀ y ∈ Stock.shown L 0 (.inl true), embed (axes h k z (sense k) x)
    (atCorner (Fabric.Tines.rackShift up flip u (a.hub u up)) (unit u)⁻¹ x)
    (Fabric.factor L) y ∈ convexHull ℝ (Lock.Plate.corners (Fabric.Tines.outline (rack up flip) L))
  rw [Fabric.Tines.corners]
  rcases a.arrives (i:=.fork) (by unfold Minor; decide) g with ⟨rfl,rfl⟩|⟨j,w,p,rfl,rfl⟩
  · change ∀ y ∈ _, embed (axes h (a.tile h up .inlet) rfl (sense (a.tile h up .inlet))
      (a.pin u up .fork)) _ _ y ∈ _
    erw [a.in_axes h up _ .fork (by decide),upstream]
    unfold pin atPin
    erw [Fabric.Tines.rackCorner (L:ℝ) h _ up flip none]
    exact Fabric.Tines.held _ big none
  obtain ⟨b,rfl⟩ := child w p
  rw [a.out_axes,ok,branch up flip b]
  unfold pin atPin
  erw [Fabric.Tines.rackCorner (L:ℝ) h _ up flip (some b)]
  exact Fabric.Tines.held _ big (some (b ^^ (up ^^ flip)))

end Job

end VertexDecision.Universal.Brace

