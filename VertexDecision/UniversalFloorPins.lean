import VertexDecision.UniversalFloorTeam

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


theorem Team.lead (T : Team D h large big Z) (l : LeadsOf u h Q) :
    pinAt big S₀ G₀ (.inr (endpiece l)) ((route u h Q).site l) =
      D.pos (Lattice.owner l) + read u ((route u h Q).site l) := by
  rcases l with ⟨a,r⟩
  rcases cases_station a with e|⟨j,rfl⟩
  · obtain ⟨Y,v,p,_,q⟩ := T.ordinary a e
    rw [(regular (endpiece ⟨a,r⟩) e p q).2.2.2,p.entry]
    exact add_comm ..
  obtain ⟨v,_,q⟩ := T.at_bar j
  rcases r with i|i
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    exact ((q (.rack false .stem)).2.2 _).trans (Garage.lead h large big D j v false)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
  exact ((q (.rack true .stem)).2.2 _).trans (Garage.lead h large big D j v true)

theorem Team.plug (T : Team D h large big Z) : Drive.Plugs D (pinAt big S₀ G₀) := by
  refine ⟨fun p _ => Canopy.pin_at D big S₀ p.dst p.right,T.lead,?_⟩
  intro a up i _
  obtain ⟨v,_,q⟩ := T.at_bar a
  exact ((q (.rack up i)).2.2 _).trans (Garage.rack_hit h large big D a v up i _)

theorem Team.local_joint (T : Team D h large big Z) (a : Address Q) (k : Pin (StationPart a))
    (m : k ∈ (blockAt u h a).data.pins) (ne : k.src ≠ k.dst) :
    pinAt big S₀ G₀ (.inr ⟨a,k.src⟩) k.left = pinAt big S₀ G₀ (.inr ⟨a,k.dst⟩) k.right ∧
    convexHull ℝ (face big S₀ G₀ (.inr ⟨a,k.src⟩)) ∩ convexHull ℝ (face big S₀ G₀ (.inr ⟨a,k.dst⟩)) =
      {pinAt big S₀ G₀ (.inr ⟨a,k.src⟩) k.left} := by
  rcases cases_station a with e|⟨j,rfl⟩
  · obtain ⟨Y,v,p,_,q⟩ := T.ordinary a e
    have i := regular ⟨a,k.src⟩ e p q
    have r := regular ⟨a,k.dst⟩ e p q
    rw [i.2.1,r.2.1,i.2.2.2,r.2.2.2]
    exact ⟨(p.pins k m).1,p.joint k m ne⟩
  obtain ⟨v,r,q⟩ := T.at_bar j
  change pinAt big S₀ G₀ (j.pack h k.src) k.left = pinAt big S₀ G₀ (j.pack h k.dst) k.right ∧
    convexHull ℝ (face big S₀ G₀ (j.pack h k.src)) ∩ convexHull ℝ (face big S₀ G₀ (j.pack h k.dst)) =
      {pinAt big S₀ G₀ (j.pack h k.src) k.left}
  rw [(q k.src).2.1,(q k.dst).2.1,(q k.src).2.2,(q k.dst).2.2]
  exact Garage.joint h large big D j r k m

end VertexDecision.Universal.Floor
