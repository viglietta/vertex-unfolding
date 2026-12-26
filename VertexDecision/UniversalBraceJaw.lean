import VertexDecision.UniversalBraceLip
import VertexDecision.UniversalBraceEnds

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

open Ten.End
open Ten.World
variable {δ : ℝ}

namespace Job
variable (a : Job Q) {k : Sheet u h Q}

def jawplate (h : 0 < u) (r : Range (1/(L:ℝ)) δ) (tiny : δ ≤ 1/10000000000) (up b : Bool) :
    Fabric.Outline (route u h Q).board u (a.tile h up (.arm b 17)) where
  rim := jaw (1/(L:ℝ)) δ up b
  origin := Jaw.offset (Bar.scale (u^4)) (a.pos u) up
  rich := cheek r tiny up b
  zero := by rw [jaw_corners]; exact (Jaw.pins _ _ _ _).2.1
  bound := by cases up <;> simp [jaw,PhysicalHinge.cycle]
  core x hx := by
    rw [jaw_corners]
    exact Jaw.core (SocketBlock.scale_pos (show 0 < u^4 from pow_pos h _)) (a.mark u h) (a.pos u)
      _ _ up b hx
  prior x hx := by
    rw [jaw_corners]
    obtain ⟨v,hv,t⟩ := a.local_slot (z:=.rack up (.arm b 17)) (by unfold Inside; simp) hx
    have f := Jaw.contact (SocketBlock.scale_pos (show 0 < u^4 from pow_pos h _)) (a.mark u h) (a.pos u)
      (1/(L:ℝ)) δ up b hv
    rcases t with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact f.1 z
    exact f.2 z

theorem jaw_fit (big : 40000 ≤ L) (r : Range (1/(L:ℝ)) δ) (tiny : δ ≤ 1/10000000000)
    {sense : Sheet u h Q → Bool} (up b : Bool) (act : sense (a.tile h up (.arm b 16)) = true) :
    Regular.fitsAt sense L (a.tile h up (.arm b 17)) (a.jawplate h r tiny up b) := by
  intro k x g z
  obtain ⟨rfl,rfl⟩ := a.jaw_arrival g z
  have eq : axes h _ z (sense (a.tile h up (.arm b 16))) (a.pin u up (.arm b 17)) = lip b := by
    rw [act]
    have d := a.in_axes h up true (.arm b 17) (by nofun) rfl
    exact d.trans (by cases up <;> cases b <;> rfl)
  have atp : atCorner (Jaw.offset (Bar.scale (u^4)) (a.pos u) up) (unit u)⁻¹
      (a.pin u up (.arm b 17)) = Jaw.rear b := by
    have w : SocketBlock.post up (.arm b 17) = Bar.joint (.arm b 17) := by
      cases up <;> cases b <;> decide
    unfold pin atPin rackPoint hub
    rw [w]
    exact Jaw.location (SocketBlock.scale_pos (show 0 < u^4 from pow_pos h _)) (a.pos u) up _
  change ∀ y ∈ Stock.shown L 0 (.inl true), embed (axes h _ z (sense (a.tile h up (.arm b 16)))
    (a.pin u up (.arm b 17))) (atCorner (Jaw.offset (Bar.scale (u^4)) (a.pos u) up) (unit u)⁻¹
      (a.pin u up (.arm b 17))) (Fabric.factor L) y ∈ convexHull ℝ (Lock.Plate.corners (jaw (1/(L:ℝ)) δ up b))
  rw [eq,atp,jaw_corners]
  exact (lip_cover (by exact_mod_cast big : 40000 ≤ (L:ℝ)) r tiny up b).contains

end Job

end VertexDecision.Universal.Brace

