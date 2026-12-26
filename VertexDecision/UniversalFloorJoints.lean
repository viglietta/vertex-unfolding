import VertexDecision.UniversalCanopyFit
import VertexDecision.UniversalFloorPins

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


theorem within {i k : StationPart a}
    (w : (blockAt u h a).data.adj i k) : (route u h Q).board.adj (.inr ⟨a,i⟩) (.inr ⟨a,k⟩) := by
  obtain ⟨p,g,r⟩ := w
  have t : p.map (Lattice.insertAt a) ∈ (Lattice.layoutData u h Q).pins :=
    List.mem_flatMap.mpr ⟨a,Lattice.jobs_all _,List.mem_map_of_mem g⟩
  refine ⟨(p.map (Lattice.insertAt a)).map Sum.inr,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem t)),?_⟩
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

theorem Team.local_clear (T : Team D h large big Z) (a : Address Q) (i k : StationPart a)
    (ne : i ≠ k) (f : ¬(blockAt u h a).data.adj i k) :
    Imprint.clears (face big S₀ G₀ (.inr ⟨a,i⟩)) (face big S₀ G₀ (.inr ⟨a,k⟩))
      (Drive.task h D a i) (Drive.task h D a k) := by
  rcases cases_station a with e|⟨j,rfl⟩
  · obtain ⟨Y,v,p,s,q⟩ := T.ordinary a e
    apply Garage.Clear.eventual _ ((List.finite_toSet _).image _) ((List.finite_toSet _).image _)
    change Garage.Clear _ _ (face big S₀ G₀ (.inr ⟨a,i⟩)) (face big S₀ G₀ (.inr ⟨a,k⟩))
    rw [(regular ⟨a,i⟩ e p q).2.1,(regular ⟨a,k⟩ e p q).2.1]
    exact (p.free _ _ ne f).imp_right fun b => ⟨_,_,s i,s k,b⟩
  obtain ⟨v,r,q⟩ := T.at_bar j
  change Imprint.clears (face big S₀ G₀ (j.pack h i)) (face big S₀ G₀ (j.pack h k)) _ _
  rw [(q i).2.1,(q k).2.1]
  exact Garage.releases h large big D j r ne f

theorem Team.inside (T : Team D h large big Z) (sm : Bounded D (1/100)) :
    Canopy.Inside D large big G₀ := by
  refine ⟨fun i => rigid D h large big Z (.inr i),fun i => T.direct (.inr i),
    T.window sm,T.lead,T.plug.rack,?_,?_⟩
  · intro q b
    have m : q.map (Sum.inr : Lattice.Parts Q → Sheet u h Q) ∈ (route u h Q).board.pins :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem b))
    have ne : q.src ≠ q.dst := by
      intro e
      have f : (q.map (Sum.inr : Lattice.Parts Q → Sheet u h Q)).src ≠
          (q.map (Sum.inr : Lattice.Parts Q → Sheet u h Q)).dst := by
        obtain ⟨i,r⟩ := List.mem_iff_get.mp m
        rw [← r]
        exact Decor.key_ne (Wire.tree h large Q) i
      exact f (congrArg Sum.inr e)
    obtain ⟨a,_,b⟩ := List.mem_flatMap.mp b
    obtain ⟨p,g,rfl⟩ := List.mem_map.mp b
    exact T.local_joint a p g (fun w => ne (congrArg (Lattice.insertAt a) w))
  rintro ⟨a,i⟩ ⟨b,k⟩ ne f
  by_cases e : a = b
  · subst b
    exact T.local_clear a i k (fun w => ne (by rw [w])) (fun r => f (within r))
  exact Imprint.unchanged ((List.finite_toSet _).image _) ((List.finite_toSet _).image _)
    ((T.window sm ⟨a,i⟩).bounds.clear (T.window sm ⟨b,k⟩).bounds
      (lt_of_lt_of_le (by norm_num) (Distance.address_pitch e)))

end VertexDecision.Universal.Floor
