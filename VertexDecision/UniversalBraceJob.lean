import VertexDecision.UniversalBracePlate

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

structure Job (Q : Fin m → Equation (Fin n)) where
  slot : Slot
  num : Fin 8
  long : Bool
  used : slot.used (n+3*m)
  assigned : Build.code Q slot num = some (.bar long)

def Minor (i : Bar.Node) := i ≠ .arm true 17
theorem Plain.minor (t : Plain i) : Minor i := by
  rintro rfl
  exact (by simp [Plain] : ¬ Plain (.arm true 17)) t

namespace Job
variable (a : Job Q) {k : Sheet u h Q}

def name : Lattice.Address Q := Lattice.address a.used a.assigned
def pos (u : ℤ) := Lattice.focus u a.slot a.num - Lattice.grid u (0,50)
def mark (u : ℤ) (h : 0 < u) :=
  Bar.rhombus (if a.long then 10000000 else 0) (u^4) (by positivity)
def hub (u : ℤ) (up : Bool) := SocketBlock.center (Bar.scale (u^4)) (a.pos u) up
def pack (h : 0 < u) (p : SocketBlock.Piece) : Sheet u h Q := .inr ⟨a.name,p⟩
def tile (h : 0 < u) (up : Bool) (i : Bar.Node) := a.pack h (.rack up i)
def lead (h : 0 < u) (up : Bool) : Lattice.LeadsOf u h Q :=
  ⟨a.name,if up then .inr (0 : Fin 1) else .inl (0 : Fin 1)⟩
def incoming (h : 0 < u) (up : Bool) (i : Bar.Node) : Sheet u h Q :=
  if i = .stem then .inl (Wire.tail (a.lead h up)) else a.tile h up (Bar.parent i)
def pin (u : ℤ) (up : Bool) (i : Bar.Node) := atPin u (a.hub u up) up i

theorem pack_inj (h : 0 < u) : Function.Injective (a.pack h) := by
  intro s t r
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj r)).2

theorem tile_active (h : 0 < u) (up : Bool) (i : Bar.Node) :
    Decor.active (a.tile h up i) = Decor.short i := rfl

theorem old (h : 0 < u) (up : Bool) (i : Bar.Node) :
    (route u h Q).board.corners (a.tile h up i) =
      (SocketBlock.corners up i).map (rackPoint u (a.hub u up)) := rfl

theorem head_active (h : 0 < u) (up : Bool) (i : Bar.Node) (b : Decor.short i = false) :
    Decor.active (a.incoming h up i) = true := by
  rw [incoming]
  split
  · rfl
  next k =>
    rw [tile_active]
    exact Bool.eq_true_of_not_eq_false (by rw [← b]; exact Decor.bar_step i k)

theorem landing (h : 0 < u) (up : Bool) :
    (route u h Q).site (a.lead h up) = a.pin u up .stem := by
  rw [Wire.site_eq,Wire.bar_end _ (t:=a.long) (by cases up <;> rfl)]
  cases up <;> rfl

def Adjacent (h : 0 < u) (up : Bool) (i : Bar.Node) (k : Sheet u h Q) (x : XY) :=
  (k = a.incoming h up i ∧ x = a.pin u up i) ∨
  ∃ j, j ≠ Bar.Node.stem ∧ Bar.parent j = i ∧ k = a.tile h up j ∧ x = a.pin u up j

end Job

end VertexDecision.Universal.Brace

