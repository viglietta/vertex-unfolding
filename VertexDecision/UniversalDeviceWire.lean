import VertexDecision.UniversalDeviceHinge

noncomputable section
namespace VertexDecision.Universal.Device
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit LeadsOf Address Leads Parts Member)
open Wire (Sheet Frame route)
open Ten.World (Pose)
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {p : Address Q}
    {l : LeadsOf u h Q} {i : Fin 8} {z : Slot} {t : Build.Test} {L : ℚ} {x : XY}
open Regular (paired)
open VertexDecision.Universal.Distance (Rail)
open VertexDecision.Universal.Lattice (StationPart)

def outlet (l : LeadsOf u h Q) : Sheet u h Q := .inl (Wire.tail l)

def axes (l : LeadsOf u h Q) (b : Bool) := Fabric.view (Wire.finish l) b true

theorem active (l : LeadsOf u h Q) : Decor.active (outlet l) = true := rfl

theorem setting (l : LeadsOf u h Q) (b : Bool) :
    (((Fabric.connectors h Q).part (outlet l) (active l)).axes b ((route u h Q).site l)) =
      axes l b :=
  Regular.axes (.inr (.inr l)) true b

theorem fork_axes (g : (Wire.onTap l).dev = .hinge) :
    axes l true = vertical (Wire.onTap l).left := by
  let a := Wire.onTap l
  have k : a.kind = .hinge := by rw [Tap.kind,g]; rfl
  have d := a.oriented
  rw [k] at d
  change poleAt a.port = if a.left then Pole.top else Pole.bottom at d
  have q : Wire.endAt l - Wire.loc (Wire.mouth l) = -(poleAt a.port).ray 1 := by
    rw [Wire.endAt,Wire.loc,Wire.mouth]
    simp only [Wire.outer,← neg_sub (Wire.atPort _ (_ + (0,1))) (Wire.atPort _ _),Wire.delta]
    rfl
  have equal {A B : Pose} (e : A.org = B.org) (x : A.u = B.u) (y : A.v = B.v) : A = B := by
    cases A; cases B; congr
  apply equal
  · unfold axes vertical
    split <;> rfl
  all_goals
    simp only [axes,Fabric.view,Fabric.hand,Fabric.across,Fabric.shaft,Trunk.transverse,q,d]
    simp only [← show a = Wire.onTap l from rfl]
    cases e : a.left <;> simp [vertical,realPt,Lock.E,Lock.N,Pole.ray]

def want (p : Address Q) := match p.val.dev with
  | .check _ => PhysicalCheck.hand p.val.port.slot p.val.port.num
  | .hinge => true
  | .bar _ => false

def Good (sense : Sheet u h Q → Bool) (p : Address Q) :=
  ∀ j : Leads u h p, sense (outlet ⟨p,j⟩) = want p

def terminal (h : 0 < u) (p : Address Q) (j : Leads u h p) : StationPart p :=
  Sum.elim (Lattice.blockAt u h p).first.get (Lattice.blockAt u h p).last.get j

def pass (h : 0 < u) (p : Address Q) (v : StationPart p) : Sheet u h Q := .inr ⟨p,v⟩

theorem lead_pair (h : 0 < u) (p : Address Q) (j : Leads u h p) :
    paired (pass h p (terminal h p j)) (outlet ⟨p,j⟩) ((route u h Q).site ⟨p,j⟩) :=
  Or.inr (List.mem_append_right _ (List.mem_map_of_mem (f := (route u h Q).pin)
    (show (Sigma.mk p j : LeadsOf u h Q) ∈ _ by simp [faces])))

end VertexDecision.Universal.Device
