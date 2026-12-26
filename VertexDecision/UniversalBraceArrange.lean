import VertexDecision.UniversalBraceFork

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

def set : (d : Device) → Lattice.Pieces d → Bool → Bool
  | .bar _,.rack up (.arm b i),w => if i.val = 0 then b ^^ up else w
  | _,_,w => w

def orient (preset : Sheet u h Q → Bool) : Sheet u h Q → Bool
  | .inl k => preset (.inl k)
  | .inr ⟨a,j⟩ => set a.val.dev j (preset (.inr ⟨a,j⟩))

namespace Job
variable (a : Job Q) {k : Sheet u h Q}

theorem compatible (preset : Sheet u h Q → Bool) : a.Compatible (orient preset) := by
  intro up b
  rfl

theorem unchanged (preset : Sheet u h Q → Bool) (up b : Bool) (j : Fin 18)
    (k : j.val ≠ 0) :
    orient preset (a.tile h up (.arm b j)) = preset (a.tile h up (.arm b j)) := by
  change (if j.val = 0 then b ^^ up else _) = _
  rw [ite_eq_right k]
  rfl

theorem kind (p : Decor.short i = false) (ordinary : ∀ b, i ≠ .arm b 17) :
    Plain i ∨ i = .fork := by
  cases i with
  | stem => exact .inl trivial
  | fork => exact .inr rfl
  | inlet => contradiction
  | arm b j =>
    have d : j.val ≠ 17 := fun e => ordinary b (by rw [show j = 17 from Fin.ext e])
    simp [Decor.short] at p
    exact .inl (show j.val % 2 = 1 ∧ j.val < 17 by omega)

theorem installed (big : 40000 ≤ L) {sense : Sheet u h Q → Bool} (ok : a.Compatible sense)
    (up : Bool) (p : Decor.short i = false) (ordinary : ∀ b, i ≠ .arm b 17) :
    ∃ T, Regular.fitsAt sense L (a.tile h up i) T := by
  rcases kind p ordinary with r|rfl
  · exact ⟨_,a.plain_fit big sense up r⟩
  exact ⟨_,a.fork_fit big ok up⟩

theorem supplied (big : 40000 ≤ L) (preset : Sheet u h Q → Bool)
    (up : Bool) (p : Decor.short i = false) (ordinary : ∀ b, i ≠ .arm b 17) :
    ∃ T, Regular.fitsAt (orient preset) L (a.tile h up i) T :=
  a.installed big (a.compatible preset) up p ordinary

end Job

end VertexDecision.Universal.Brace

