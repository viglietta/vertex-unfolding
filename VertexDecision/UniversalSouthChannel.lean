import VertexDecision.UniversalSouthGrid

noncomputable section
namespace VertexDecision.Universal.South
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

open Distance (Rail Block)
open Wire (Frame)
open Regular (cell)
variable {v : Distance.Block Q} {p : Pt} {r : Wire.Frame u h Q} {x : V2}

theorem channel (e : Distance.Rail u h Q) :
    -25603 ≤ (Rail.start e).2 + (Rail.stop e).2 := by
  have w := Rail.adj e
  unfold step at w
  rcases e with k|k
  · change -25603 ≤ (Trunk.place (trunk k)).2 + (Trunk.place (crown k)).2
    change |(Trunk.place (trunk k)).1 - (Trunk.place (crown k)).1| +
      |(Trunk.place (trunk k)).2 - (Trunk.place (crown k)).2| = 1 at w
    have a := foot (trunk k)
    have b := foot (crown k)
    simp only [abs_eq_max_neg] at w
    omega
  have g : -2606 < (Outlet.stop k).2 := by
    rcases k with t|l
    · exact lead t
    have b := (Outlet.close (Wire.onTap l).port (Outlet.target_ok (Wire.onTap l).kind (Wire.key l))).2
    change |(Wire.endAt l).2 - (Wire.onTap l).port.base.2| < 46 at b
    have a := stop (Wire.onTap l).port
    rw [abs_lt] at b
    change -2606 < (Wire.endAt l).2
    omega
  change -2606 < (Rail.stop (.inr k)).2 at g
  simp only [abs_eq_max_neg] at w
  omega

theorem back (e : Distance.Rail u h Q) (f : Bool) (eq : Block.cell (bottom Q) = Regular.socket e f) :
    (Regular.other e f).2 - (Regular.socket e f).2 = 1 := by
  have z : -25603 ≤ (Regular.socket e f).2 + (Regular.other e f).2 := by
    cases f
    · exact channel e
    change -25603 ≤ (Rail.stop e).2 + (Rail.start e).2
    rw [add_comm]
    exact channel e
  have t := Regular.adjacent e f
  have g : (Regular.socket e f).2 = -12802 := congrArg Prod.snd eq.symm
  simp only [step,abs_eq_max_neg] at t
  omega

theorem mask (sense : Sheet u h Q → Bool) (i : Fin 4) (ne : i ≠ 2) :
    Regular.mask sense (bottom Q) i = none := by
  have k : ¬Regular.reaches h (bottom Q) i := by
    rintro ⟨⟨e,f⟩,eq,w⟩
    change realPt (Regular.other e f - Regular.socket e f) = Regular.axis i at w
    have g : (Regular.axis i).2 = 1 := by
      rw [← w]
      simp [realPt,back e f eq]
    fin_cases i <;> first | exact ne rfl | norm_num [Regular.axis,Regular.spin,Regular.turn] at g
  rw [Regular.mask,dite_eq_right k]

theorem apartment (a : Address Q) : -5120 ≤ (Distance.site a).2 := by
  have t : (-2560:ℝ) ≤ (a.val.port.base.2:ℝ) := by exact_mod_cast stop a.val.port
  change -5120 ≤ 2*(a.val.port.base.2:ℝ)
  linarith

end VertexDecision.Universal.South
