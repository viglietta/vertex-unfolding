import VertexDecision.UniversalWideWorks
import VertexDecision.UniversalSweepExact
import VertexDecision.UniversalBeamLens
import VertexDecision.UniversalProngFork

noncomputable section
namespace VertexDecision.Universal.Yard
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (unit rate Parts Address LeadsOf)
open Fabric.Wide (Profiles)
open Travel (Profile Broad)
open SocketBlock (Piece)
open Wire (Sheet route)
open TileTime (stations)
open Ten.End (Range)
open scoped Classical
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 6000
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {d δ : ℝ} {a : Brace.Job Q} {up b : Bool} {i j : Bar.Node} {x : XY}

def Contract (a : Brace.Job Q) (h : 0 < u) (w : ℝ) (k : XY → ℝ) (enters : XY → Prop) :
    Piece → Prop
  | .rack up i =>
    6/25 ≤ w ∧ k (a.pin u up i) ≤ 6/25 ∧ enters (a.pin u up i) ∧
    (∀ j, j ≠ .stem → Bar.parent j = i → k (a.pin u up j) ≤ 6/25) ∧
    (up = false → i = .arm true 17 → k (a.pos u) ≤ Beam.limit)
  | .stick =>
    w = Beam.limit ∧ k (a.mark u h).origin ≤ 6/25 ∧ k (a.mark u h).tip ≤ 7/50 ∧
      enters (a.mark u h).origin
  | .cap => 7/50 ≤ w ∧ k 0 ≤ Beam.limit ∧ enters 0

def Good (a : Brace.Job Q) (h : 0 < u) (z : Piece) {xs : List V2} (o : V2)
    (p : Profile xs) :=
  Contract a h p.width (p.limit ∘ atCorner o (unit u)⁻¹)
    (p.can ∘ atCorner o (unit u)⁻¹) z

def Obtain (a : Brace.Job Q) (h : 0 < u) (z : Piece)
    (t : Fabric.Outline (route u h Q).board u (a.pack h z)) :=
  ∃ p : Profile t.rim, Good a h z t.origin p

theorem lens_can {xs : List V2} (p : Profile xs) {v y : V2}
    (g : PatternFit xs 1 p.width p.limit (Lens.applyTo v))
    (lead : Leads v y (Lock.Plate.corners xs)) (axis : rational2 v)
    (pt : rational2 y) (q : ∀ x ∈ Lock.Plate.corners xs, rational2 x) :
    p.can y := by
  refine ⟨_,g,fun x hx ne => ?_⟩
  rw [Lens.applyTo,Lens.applyTo,Lens.convert (Lens.exact_lens axis pt),
    Lens.convert (Lens.exact_lens axis (q x hx))]
  exact lead x hx ne

theorem rateQ (u : ℤ) : ScalarQ (rate u) := .div .one ⟨(u:ℚ),by simp⟩
theorem smallQ (L : ℚ) : ScalarQ (1/(L:ℝ)) := .div .one ⟨L,rfl⟩
theorem tinyQ (u : ℤ) : ScalarQ (rate u^2) := by
  have k := rateQ u
  scalar_closure

theorem limit : 0 < Beam.limit ∧ Beam.limit ≤ 7/50 ∧ Beam.limit ≤ 6/25 := by
  norm_num [Beam.limit,Lock.Plate.thin]

theorem no_child (b : Bool) (i : Bar.Node) : Bar.parent i ≠ .arm b 17 := by
  cases i with
  | arm c j =>
    rw [Bar.parent]; split
    · nofun
    intro t
    have a := congrArg Fin.val (Bar.Node.arm.inj t).2
    change j.val - 1 = 17 at a
    omega
  | _ => nofun

theorem no_bar (a : Brace.Job Q) : ¬ Device.supported a.name := by
  rintro (q|⟨_,q⟩) <;> contradiction

end VertexDecision.Universal.Yard

