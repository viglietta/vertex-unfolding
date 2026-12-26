import VertexDecision.UniversalFloorJoints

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


theorem bar_only (i : StationPart a) {x : XY} (g : Hook (.inr ⟨a,i⟩ : Sheet u h Q) x) :
    ∃ j : Job Q, a = j.name := by
  rcases cases_station a with e|v
  · exact (Bool.false_ne_true ((Device.passive e h i).symm.trans g.live)).elim
  exact v

theorem Team.rows (T : Team D h large big Z) (sm : Bounded D (1/100))
    (ok : Allowed d L α δ) (len : Awning.Short d L) : Canopy.LocalRows D large big G₀ d α := by
  have windows : ∀ i x (g : Hook (.inr i : Sheet u h Q) x) b k, k ≤ d+2 →
      District.Window D h large big i (Canopy.outside large big G₀ d α (.inr i) x g b k) := by
    rintro ⟨a,i⟩ x g b k r
    obtain ⟨j,rfl⟩ := bar_only i g
    obtain ⟨v,_,q⟩ := T.at_bar j
    exact Garage.hook_window large big sm j v i g (q i).1 ok len b r
  refine ⟨windows,?_,?_,?_⟩
  · rintro ⟨a,i⟩ x g b
    obtain ⟨j,rfl⟩ := bar_only i g
    obtain ⟨v,_,q⟩ := T.at_bar j
    exact Garage.hook_spine h large big D j v i g (q i).1 d α b
  · rintro ⟨a,i⟩ x g b k r ⟨z,l⟩ ne
    by_cases e : a = z
    · subst z
      obtain ⟨j,rfl⟩ := bar_only i g
      obtain ⟨v,t,q⟩ := T.at_bar j
      exact Garage.hook_far large big D j t i g (q i).1 ok len b r (q l).1
        (fun w => ne (by rw [w]))
    exact (windows ⟨a,i⟩ x g b k r).bounds.clear (T.window sm ⟨z,l⟩).bounds
      (lt_of_lt_of_le (by norm_num) (Distance.address_pitch e))
  rintro ⟨a,i⟩ x g ⟨z,l⟩ y f ne b c k w r t
  by_cases e : a = z
  · subst z
    obtain ⟨j,rfl⟩ := bar_only i g
    obtain ⟨v,_,q⟩ := T.at_bar j
    exact Garage.hook_pair large big D j v i l g f (q i).1 (q l).1
      (fun e => ne (by obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; rfl)) ok len b c r t
  exact (windows ⟨a,i⟩ x g b k r).bounds.clear (windows ⟨z,l⟩ y f c w t).bounds
    (lt_of_lt_of_le (by norm_num) (Distance.address_pitch e))

theorem arrange (large : 10^9 ≤ u) (big : 40000 ≤ L) (tr : Routed D M)
    (ok : Allowed d L α δ) (len : Awning.Short d L) :
    ∃ G, Printing.Main big (stations h Q large big) D G ∧ Printing.Outliers big (stations h Q large big) G d α := by
  obtain ⟨Z,T⟩ := team h large big tr.small
  have F : Canopy.Framed D big (stations h Q large big) (place D h large big Z) := fun _ => rfl
  exact ⟨place D h large big Z,F.main tr ok len (T.inside tr.small),
    F.outliers tr ok len (T.window tr.small) (T.rows tr.small ok len)⟩

end VertexDecision.Universal.Floor
