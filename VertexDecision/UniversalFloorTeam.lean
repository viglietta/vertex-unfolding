import VertexDecision.UniversalFloor
import VertexDecision.UniversalGarageHook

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

local notation "S₀" => stations h Q large big
local notation "G₀" => place D h large big Z

theorem cases_station (a : Address Q) : Device.supported a ∨ ∃ j : Job Q, a = j.name := by
  rcases a with ⟨⟨⟨z,i,b⟩,w,f,c⟩,r⟩
  change b = true at r
  subst b
  cases w with
  | check t => exact .inl (.inr ⟨t,rfl⟩)
  | hinge => exact .inl (.inl rfl)
  | bar long => exact .inr ⟨⟨z,i,long,f,c⟩,rfl⟩

theorem regular (k : Lattice.Parts Q) (e : Device.supported k.1)
    {Y v} (plan : District.Plan D h large big e Y v)
    (eq : ∀ i, Z ⟨k.1,i⟩ = District.poseAt h large big e Y i) :
    PhysicalHinge.Direct (Z k) ∧
    face big S₀ G₀ (.inr k) = District.fieldSet h large big e Y k.2 ∧
    District.Window D h large big k (face big S₀ G₀ (.inr k)) ∧
    ∀ x, pinAt big S₀ G₀ (.inr k) x = (Y k.2).view (read u x) := by
  rcases k with ⟨a,i⟩
  simp only [face,pinAt,place,Sum.elim_inr,eq i]
  exact Canopy.actual plan i

theorem Team.at_bar (T : Team D h large big Z) (j : Job Q) :
    ∃ v : Turn, v.act (Supply.Bank.input u j.long) = Measure.liftAt D j ∧
      ∀ k, G₀ (j.pack h k) = (Garage.pose h large big D j v k).view ∧
        face big S₀ G₀ (j.pack h k) = Garage.marks h large big D j v k ∧
        ∀ x, pinAt big S₀ G₀ (j.pack h k) x = Garage.hit h large big D j v k x := by
  obtain ⟨v,r,q⟩ := T.bank j
  refine ⟨v,r,fun k => ?_⟩
  have e : G₀ (j.pack h k) = (Garage.pose h large big D j v k).view := congrArg Pose.view (q k)
  refine ⟨e,?_,fun x => ?_⟩
  · rw [face,e]; rfl
  rw [pinAt,e]; rfl

theorem Team.window (T : Team D h large big Z) (sm : Bounded D (1/100)) (k : Lattice.Parts Q) :
    District.Window D h large big k (face big S₀ G₀ (.inr k)) := by
  rcases k with ⟨a,k⟩
  rcases cases_station a with e|⟨j,rfl⟩
  · obtain ⟨Y,v,p,_,q⟩ := T.ordinary a e
    exact (regular ⟨a,k⟩ e p q).2.2.1
  obtain ⟨v,r,q⟩ := T.at_bar j
  change District.Window _ _ _ _ _ (face _ _ _ (j.pack h k))
  rw [(q k).2.1]
  exact (Garage.equipment h large big D j r k).window sm

theorem Team.direct (T : Team D h large big Z) : Imprint.Direct G₀ := by
  rintro (i|⟨a,k⟩)
  · exact Canopy.orientation D big S₀ i
  rcases cases_station a with e|⟨j,rfl⟩
  · obtain ⟨Y,v,p,_,q⟩ := T.ordinary a e
    exact (regular ⟨a,k⟩ e p q).1
  obtain ⟨v,_,q⟩ := T.bank j
  change PhysicalHinge.Direct (Z ⟨j.name,k⟩)
  rw [q]
  exact Garage.direct _ _ _ _ _ _ _

theorem rigid (D : Design Q (rate u)) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (Z : Lattice.Parts Q → Pose) : Imprint.Rigid (place D h large big Z) := by
  rintro (i|k)
  · exact Canopy.rigid _ _ _ _
  exact Stock.rigid (Z k)

end VertexDecision.Universal.Floor
