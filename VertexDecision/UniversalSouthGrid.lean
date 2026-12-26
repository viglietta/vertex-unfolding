import VertexDecision.UniversalFloorExact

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

theorem bring (s : Slot) (e : -640 ≤ p.1 ∧ p.1 ≤ 640 ∧ -640 ≤ p.2 ∧ p.2 ≤ 640) :
    -640 ≤ (s.bring p).2 := by
  have g : 0 ≤ s.origin.2 := by
    unfold Slot.origin Bay.center
    cases s.bay <;> simp [Bay.addr] <;> omega
  unfold Slot.bring
  split <;> simp only [Prod.snd_add,Prod.snd_swap] <;> omega

theorem stop (v : Port) : -2560 ≤ v.base.2 := by
  obtain ⟨a,b⟩ := Trace.Rail.span v.num
  have k := bring (p:=Trace.Rail.a v.num) v.slot ⟨by change -640 ≤ Trace.Rail.atX v.num; omega,
    by change Trace.Rail.atX v.num ≤ 640; omega,by simp [Trace.Rail.a],by simp [Trace.Rail.a]⟩
  change -2560 ≤ 4 * (v.slot.bring _).2
  omega

theorem path {l : ℕ} {v : Node} (e : p ∈ paths l designs v) :
    -3200 ≤ p.2 ∧ (p.2 = -3200 → p.1 = 0) := by
  rcases e with e|⟨s,_,e⟩
  · cases v with
    | main i j =>
      simp only [Node.foot,Node.Y,Node.col,regular,wing,decide_eq_true_eq] at e
      omega
    | aux i j =>
      have g := middle_bounds e
      simp only [Node.Y] at g
      omega
  have z : -640 ≤ p.2 := by
    rcases e with ⟨_,q,b,rfl⟩|⟨_,q,b,rfl⟩
    · have t := Trace.Rail.inside b
      exact bring s (by omega)
    have t := Trace.Rail.inside (p:=-q) b
    simp only [Prod.fst_neg,Prod.snd_neg] at t
    exact bring s (by omega)
  omega

theorem foot {l : ℕ} (k : GridPieces l) :
    -12802 ≤ (Trunk.place k).2 ∧ ((Trunk.place k).2 = -12802 → (Trunk.place k).1 = 0) := by
  have t : Trunk.place k ∈ carrier l designs (node k.1) := k.2.property
  obtain ⟨p,a,b⟩ := t
  have c := path a
  change Trace.offset ((Trunk.place k).1-4*p.1) ((Trunk.place k).2-4*p.2) at b
  simp only [Trace.offset,abs_eq_max_neg] at b
  omega

theorem lead (t : Wire.Site Q) : -2606 < (Wire.loc t).2 := by
  have b := (Outlet.close t.1.port (Outlet.local_ok _ t.1.left t.2).1).2
  change |(Wire.loc t).2 - t.1.port.base.2| < 46 at b
  have a := stop t.1.port
  rw [abs_lt] at b
  omega

def bottom (Q : Fin m → Equation (Fin n)) : Distance.Block Q :=
  .inl ⟨.inl (0,0),⟨(0,-12802),⟨(0,-3200),.inl (by
    change regular 160 true 0 (-3200)
    exact .inl ⟨rfl,.inr ⟨rfl,by decide⟩,by decide⟩),by
    change Trace.offset 0 (-2)
    exact .inr (.inr ⟨rfl,rfl⟩)⟩⟩⟩

theorem coordinates (Q : Fin m → Equation (Fin n)) : Block.cell (bottom Q) = (0,-12802) := rfl

theorem low (v : Distance.Block Q) :
    -12802 ≤ (Block.cell v).2 ∧ ((Block.cell v).2 = -12802 → v = bottom Q) := by
  rcases v with g|t
  · refine ⟨(foot g).1,fun e => Block.injective (Prod.ext ((foot g).2 e) e)⟩
  have b := lead t
  change -12802 ≤ (Wire.loc t).2 ∧ ((Wire.loc t).2 = -12802 → _)
  omega

end VertexDecision.Universal.South
