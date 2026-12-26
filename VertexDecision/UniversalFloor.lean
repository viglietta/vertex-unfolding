import VertexDecision.UniversalPrintingRows
import VertexDecision.UniversalGarageAlign
import VertexDecision.UniversalGarageRows
import VertexDecision.UniversalCanopyFrame

noncomputable section
namespace VertexDecision.Universal.Floor
open Flare Trace Trace.Build Tilt Branches UniversalWrite
open VertexDecision.Array (Equation)
open Wire (Sheet route)
open VertexDecision.Universal.Lattice (rate)
open Decor (Sound Weld main anchor)
open Printer (PrintOrder)
open Fabric.Wide (part origin base seat)
open Ten.World (Pose)
open scoped Classical
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {sense : Sheet u h Q → Bool} {big : 40000 ≤ L}
    {S : TileTime.Stations L sense} {d : ℕ} {α : ℕ → Turn}
    {D : Design Q (rate u)} {G : Sheet u h Q → V2 → V2}
    {large : 10^9 ≤ u} {δ : ℝ} {M : Sheet u h Q → Motion}

open VertexDecision.Universal.Lattice (Address StationPart Parts LeadsOf endpiece blockAt read)
open TileTime (stations)
open Distance (Routed Bounded)
open Brace (Job)
open Printing (face pinAt Hook row)
open Ten.Opening (Allowed)
variable {a : Address Q} {Z : Lattice.Parts Q → Pose} {j : Job Q}

def Usable (D : Design Q (rate u)) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (a : Address Q) (e : Device.supported a) (Z : StationPart a → Pose) :=
  ∃ Y v, District.Plan D h large big e Y v ∧
    (∀ k, Stage.Speed (Drive.task h D a k) (v k)) ∧
    ∀ k, Z k = District.poseAt h large big e Y k

theorem usable (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (small : Bounded D (1/100)) (a : Address Q) (e : Device.supported a) :
    ∃ Z, Usable D h large big a e Z := by
  rcases a with ⟨⟨⟨z,i,b⟩,w,f,c⟩,r⟩
  change b = true at r
  subst b
  change z.used (n+3*m) at f
  change Build.code Q z i = some w at c
  cases w with
  | check t =>
    refine ⟨District.poseAt h large big e (PhysicalCheck.pose D z i 0),_,_,District.check_plan h large big small f c,?_,fun _ => rfl⟩
    exact PhysicalCheck.speed h D z i
  | hinge =>
    have eq : i = 3 := Distance.hinge_index (Lattice.address f c) rfl
    subst i
    obtain ⟨Y,v⟩ := PhysicalHinge.station (L:=(L:ℝ)) large (by exact_mod_cast big)
      D (Lattice.address f c) rfl
    exact ⟨District.poseAt h large big e Y,_,_,District.hinge_plan h large big small f c v,fun _ => .fixed,fun _ => rfl⟩
  | bar long =>
    change Build.Device.bar long = .hinge ∨ ∃ t, Build.Device.bar long = .check t at e
    rcases e with k|⟨_,k⟩ <;> contradiction

structure Team (D : Design Q (rate u)) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (Z : Lattice.Parts Q → Pose) : Prop where
  ordinary : ∀ a, ∀ e, Usable D h large big a e (fun k => Z ⟨a,k⟩)
  bank : ∀ j : Job Q, ∃ v : Turn, v.act (Supply.Bank.input u j.long) = Measure.liftAt D j ∧
    ∀ k, Z ⟨j.name,k⟩ = Garage.pose h large big D j v k

theorem team (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (small : Bounded D (1/100)) :
    ∃ Z, Team D h large big Z := by
  choose v act works using Measure.install h large big D
  let Z (k : Lattice.Parts Q) : Pose := by
    rcases k with ⟨a,k⟩
    by_cases e : Device.supported a
    · exact (usable h large big small a e).choose k
    rcases a with ⟨⟨⟨z,i,b⟩,w,f,c⟩,r⟩
    cases w with
    | check t => exact (e (.inr ⟨t,rfl⟩)).elim
    | hinge => exact (e (.inl rfl)).elim
    | bar long =>
      let j : Job Q := ⟨z,i,long,f,c⟩
      exact Garage.pose h large big D j (v j) k
  refine ⟨Z,?_,?_⟩
  · intro a e
    have eq : (fun k => Z ⟨a,k⟩) = (usable h large big small a e).choose := by
      funext k
      simp only [Z,dite_eq_left e]
    rw [eq]
    exact (usable h large big small a e).choose_spec
  intro j
  refine ⟨v j,act j,fun k => ?_⟩
  have no : ¬Device.supported j.name := by
    change ¬(Build.Device.bar j.long = .hinge ∨ ∃ t, Build.Device.bar j.long = .check t)
    simp
  simp only [Z,dite_eq_right no]
  rfl

def place (D : Design Q (rate u)) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (Z : Lattice.Parts Q → Pose) : Sheet u h Q → V2 → V2 :=
  Sum.elim (fun i => (Canopy.position D big (stations h Q large big) i).view)
    (fun k => (Z k).view)

end VertexDecision.Universal.Floor
