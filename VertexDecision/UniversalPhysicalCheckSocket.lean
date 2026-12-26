import VertexDecision.UniversalPhysicalCheckProfile

noncomputable section
namespace VertexDecision.Universal.PhysicalCheck
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit)
open Ten Ten.Contact Ten.End
open Ten.World (Pose)
open PhysicalHinge (cycle occurs ten shift shift_view Direct shift_direct)
open UniversalWrite (Spread)

variable {d δ s j k ε : ℝ} {p q v w : V2} {u : ℤ} {z : Slot} {i : Fin 8}
    {t : Build.Test} {m n : ℕ} {Q : Fin m → Equation (Fin n)}

variable {D : Design Q (rate u)}
open UniversalWrite (Stage Arm)
open VertexDecision.Universal.Lattice (LeadsOf)
open scoped Classical

variable {L : ℝ}

def panel (z : Slot) (i : Fin 8) (b : Bool) : Pose :=
  if b then ⟨0,-transverseAxis z i,-inward z i,Lock.Plate.axes_neg (panel_axes z i)⟩
  else ⟨0,transverseAxis z i,inward z i,panel_axes z i⟩

def jack (z : Slot) (i : Fin 8) (b : Bool) :=
  if b then focus z i + (23/8:ℝ) • inward z i else focus z i - (23/8:ℝ) • inward z i

def height (u : ℤ) (t : Build.Test) (b : Bool) := if b then t.rise (rate u^4) else 0

theorem height_ok (u : ℤ) (t : Build.Test) (b : Bool) :
    |height u t b| ≤ 2*(rate u^2)^2 := by
  cases b
  · simp [height]; positivity
  exact Lattice.rise_bound u t

theorem shape (d : ℝ) (u : ℤ) (z : Slot) (i : Fin 8) (t : Build.Test) (b : Bool) :
    marks d u z i t b =
      embed (panel z i b) (jack z i b) 1 ''
        Set.range (comparisonPlate d (rate u^2) (incline i t) (height u t b)) := by
  rw [actual]
  cases b <;> simp only [Contact.station,pairEnds,compareAt,Contact.centered,
    panel,jack,height,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    apply Set.image_congr
    intro x _
    simp [Lock.Plate.world,embed,sub_eq_add_neg,add_smul]
  abel

theorem socket_peak (a : Range d (rate u^2)) (z : Slot) (i : Fin 8) (t : Build.Test)
    (b : Bool) :
    peak (-(panel z i b).v) (jack z i b) (marks d u z i t b) := by
  rw [shape]
  exact at_end a (Lattice.incline_bound i t) (height_ok u t b) _ _

theorem socket_receives (a : Range (1/L) (rate u^2)) (z : Slot) (i : Fin 8)
    (t : Build.Test) (b : Bool) :
    Ten.World.Receiver ((embed (panel z i b) (jack z i b) (Fabric.factor L)) ⁻¹'
      convexHull ℝ (marks (1/L) u z i t b)) L := by
  rw [shape]
  exact receives a (height_ok u t b) _ _ _

theorem socket_pos (hu : 0 < u) (a : Tap Q) (e : a.dev = .check t) (k : Bool) :
    read u (Wire.landing u a.port a.kind k) = jack a.port.slot a.port.num (!a.left) := by
  rw [Wire.align,e]
  simpa only [Bool.not_not,jack] using rear_pt hu a.port.slot a.port.num t (!a.left) k

def pin (D : Design Q s) (z : Slot) (i : Fin 8) (ε : ℝ) (b : Bool) :=
  (pose D z i ε b).view (jack z i b)

theorem panel_peak (a : Range d (rate u^2)) (D : Design Q (rate u)) (z : Slot)
    (i : Fin 8) (t : Build.Test) (ε : ℝ) (b : Bool) :
    peak (-(panel z i b).v) (pin D z i ε b) (face d D z i t ε b) := by
  obtain ⟨r,h⟩ := socket_peak a z i t b
  refine ⟨Set.mem_image_of_mem _ r,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rcases h _ hx with eq|lt
  · exact .inl (congrArg _ eq)
  right
  simp [pin,pose,shift_view,dot2] at lt ⊢
  linarith only [lt]

end VertexDecision.Universal.PhysicalCheck
