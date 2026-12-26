import VertexDecision.TwinFit
import VertexDecision.TwinDeck
import VertexDecision.TwinAngles
import VertexDecision.TwinSpacing
import VertexDecision.TuneCost
import VertexDecision.FinalCost
import VertexDecision.Ticks

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open scoped Classical
set_option synthInstance.maxSize 16384
open DiskSection
set_option maxHeartbeats 1000000

variable {U K R : Type} {A : Pins U K R} [Fintype R]
    {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} {B L M ε ρ t h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
    {s : Seeds} {h' ν' depth' d' r' : ℝ} {n N : ℕ}

variable [Fintype U] [Fintype K]
    {G : Links A.Tile (Nonroot j)} {τ : A.Lift sel} {C : Cladding A.WallIndex sel}
local notation "Markers" => UnitDisk A.WallIndex sel
local notation "V" => D.platform X pos δ S h ν d r
local notation "Floor" => joined S.order (pos d) V C
local notation "RimAt" => rimPos sel (assign (pos d) V C)
local notation "Cut" => splitEdge A.plates.special sel

structure Sampled (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (w : U → ℝ) (S : A.Design sel) (B L M ε ρ h ν depth d r : ℝ) : Prop where
  upright : A.Upright (X d) (pos d) (δ d) w
  aligned : D.Aligned X pos ε d
  tall : 4*(B+1) ≤ D.H-(pos d (A.point A.root)).2.2
  range : Range A (X d) (pos d) D.H L
  upper : h < 1/4
  safe : ∀ j, WallLine.Safe (D.frame X pos d j) (δ d) (D.rate j) h r ε
  fit : D.Fits X pos δ w ρ h r d
  overlay : A.plan.Overlay A.plates.special (D.low X pos d) (D.centers X pos S ν d)
      (D.lifted X pos h r d) (D.dips X pos S h ν d r) (δ d) (D.platform X pos δ S h ν d r)
  signs : D.AngleSigns X pos δ S h ν depth d r (DiskArms.tilt M)
  install : ∃ τ C rank, D.Deck X pos δ S h ν depth d r τ C ∧
    (∀ e, SmallRat (Nat.card (UnitDisk A.WallIndex sel)+1) (rank e)) ∧
    Spacing M (slots (UnitDisk A.WallIndex sel))
      (joined S.order (pos d) (D.platform X pos δ S h ν d r) C)
      (rimPos sel (assign (pos d) (D.platform X pos δ S h ν d r) C)) rank

private theorem spacingBudget (n : ℕ) :
    1000*(8*(53000*(n+1))+12) ≤ 500000000*(n+1) := by omega

theorem TwinRoof.sample (a : D.TwinRoof X pos δ S s h ν depth d r h' ν' depth' d' r' n)
    (cost : D.TuneCost n L M t ε ρ) (wcost : ∀ i, SmallRat n (w i))
    (bcost : SmallRat n B) (angle : SmallRat n (DiskArms.tilt M))
    (number : Nat.card Markers + 1 ≤ n) (agree : Agrees s N) (budget : 500000000*(n+1) ≤ N)
    (z : D.Tuned X pos δ w sel B L M t ε ρ) (hit : A.plan.Hits G sel) (tree : G.Tree)
    (u : A.Upright (X d') (pos d') (δ d') w)
    (f : D.Fixed X pos δ w S B L M ε ρ h ν depth d r) (k : D.SetUp X pos S h ν depth d r)
    (p : D.AngleSigns X pos δ S h ν depth d r (DiskArms.tilt M)) :
    D.Sampled X pos δ w S B L M ε ρ h' ν' depth' d' r' := by
  have mid := agree.mono (show 3000000*(n+1) ≤ N by omega)
  have o := a.aligned z.built cost.eps f.aligned mid (by omega)
  obtain ⟨τ,C,C',b,b',ov⟩ := a.paired mid k z.built f.aligned f.upright o u hit tree
  obtain ⟨rank,_,q,space⟩ := f.place τ C b.rim b.decked b.raised b.core
  refine ⟨u,o,a.tall f.tall bcost mid (by omega),a.range f.range cost.box mid (by omega),
    (a.setUp mid k).tiny,a.safeWall z.built o mid (by omega) f.safe,
    a.fit f.fit wcost cost.slack mid (by omega),ov,a.angles angle mid p,
    τ,C',rank,b',q,?_⟩
  have l : n ≤ 53000*(n+1) := by omega
  have m := number.trans l
  unfold joined coreFace rimPos at space ⊢
  exact Spacing.move (slot := socket sel) space (a.assigned b b') (cost.scale.mono l)
    ((slots_cost Markers).mono m) (fun i => (q i).mono m) (agree.mono ((spacingBudget n).trans budget))

end VertexDecision.Cap.Pins.Parameters
