import VertexDecision.UniversalBraceTurn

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
namespace Job
variable (a : Job Q) {k : Sheet u h Q}

variable (big : 40000 ≤ L) (sense : Sheet u h Q → Bool)

def mask (up : Bool) (i : Bar.Node) := mode up i (sense (a.incoming h up i)) (sense (a.tile h up (after i)))

def regular (h : 0 < u) (big : 40000 ≤ L) (sense : Sheet u h Q → Bool) (up : Bool) (t : Plain i) :
    Fabric.Outline (route u h Q).board u (a.tile h up i) where
  rim := Regular.rim (1/(10*L)) (a.mask sense up i)
  origin := shift u (a.hub u up) up i
  rich := Regular.shifted (Regular.small (by exact_mod_cast big : 40000 ≤ (L:ℝ)))
  zero := Regular.zero
  bound := by
    have f : Regular.Few (a.mask sense up i) := small _ _ _ _
    rw [Regular.rim,List.length_map,Regular.stock,Regular.sides]
    unfold Regular.Few at f
    omega
  core y hy := by
    rw [a.old] at hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact Brace.core h _ up t hz
  prior x hx := by
    apply corner h _ up t
    obtain ⟨_,b⟩ := a.old_slot t.minor hx
    rcases b with ⟨_,rfl⟩|⟨j,k,r,_,rfl⟩
    · exact .inl rfl
    rw [following t k r]
    exact .inr rfl

theorem plain_fit (up : Bool) (t : Plain i) :
    Regular.fitsAt sense L (a.tile h up i) (a.regular h big sense up t) := by
  intro k x g z
  change ∀ y ∈ Stock.shown L 0 (.inl true), embed (axes h k z (sense k) x)
    (atCorner (shift u (a.hub u up) up i) (unit u)⁻¹ x) (Fabric.factor L) y ∈
      convexHull ℝ (Regular.outline (1/(10*L)) (a.mask sense up i))
  rcases a.arrives t.minor g with ⟨rfl,rfl⟩|⟨j,l,p,rfl,rfl⟩
  · rw [a.front_view,pin,front h]
    apply Regular.full big
    simp [mask,mode]
  obtain rfl := following t l p
  rw [a.back_view,pin,back h _ up t]
  apply Regular.full big
  simp [mask,mode,(verified up t).1.symm]

end Job

end VertexDecision.Universal.Brace

