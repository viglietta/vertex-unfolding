import VertexDecision.Sampled
import VertexDecision.SweepDeck
import VertexDecision.ScreenSortable
import VertexDecision.RankTransfer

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


open GridSweep

def Executed (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (w : U → ℝ) (S : A.Design sel) (B L M ε ρ h ν depth d r : ℝ)
    (τ : A.Lift sel) :=
  D.Sampled X pos δ w S B L M ε ρ h ν depth d r ∧
  ∃ C rank, D.Deck X pos δ S h ν depth d r τ C ∧
    (∀ e, SmallRat (Nat.card (UnitDisk A.WallIndex sel)+1) (rank e)) ∧
    Spacing M (slots (UnitDisk A.WallIndex sel))
      (joined S.order (pos d) (D.platform X pos δ S h ν d r) C)
      (rimPos sel (assign (pos d) (D.platform X pos δ S h ν d r) C)) rank ∧
    SortedBy M (rimPos sel (assign (pos d) (D.platform X pos δ S h ν d r) C)) rank

private theorem spacingBudget (n : ℕ) :
    1000*(8*(53000*(n+1))+12) ≤ 500000000*(n+1) := by omega

theorem TwinRoof.sweep (a : D.TwinRoof X pos δ S s h ν depth d r h' ν' depth' d' r' n)
    (cost : D.TuneCost n L M t ε ρ) (wcost : ∀ i, SmallRat n (w i))
    (bcost : SmallRat n B) (angle : SmallRat n (DiskArms.tilt M))
    (number : Nat.card Markers + 1 ≤ n) (agree : Agrees s N) (budget : 500000000*(n+1) ≤ N)
    (z : D.Tuned X pos δ w sel B L M t ε ρ) (hit : A.plan.Hits G sel) (tree : G.Tree)
    (u : A.Upright (X d') (pos d') (δ d') w)
    (f : D.Fixed X pos δ w S B L M ε ρ h ν depth d r) (k : D.SetUp X pos S h ν depth d r)
    (p : D.AngleSigns X pos δ S h ν depth d r (DiskArms.tilt M))
    (sort : D.Sortable X pos δ S M h ν depth d r)
    [DecidableEq (Ordinary A.WallIndex sel)]
    {T : GridTables A sel} (data : D.TableAt X pos δ S h' ν' d' r' T)
    (rows : List (Check (Ordinary A.WallIndex sel) (Join j A.WallIndex))) (full : ∀ l, l ∈ rows)
    (steps : List (Ordinary A.WallIndex sel)) (covers : ∀ i, i ∈ steps)
    (init : Fin (A.sizeGrid sel)) :
    D.Executed X pos δ w S B L M ε ρ h' ν' depth' d' r' (GridSweep.sweep T.score rows init steps) := by
  refine ⟨a.sample cost wcost bcost angle number agree budget z hit tree u f k p,?_⟩
  let τ := GridSweep.sweep T.score rows init steps
  have mid := agree.mono (show 3000000*(n+1) ≤ N by omega)
  have o := a.aligned z.built cost.eps f.aligned mid (by omega)
  have k' := a.setUp mid k
  have ov := k'.toStaged.overlay z.built o u k'.slots
  have v := data.sweep k' ov rows full steps covers init
  obtain ⟨C,C',b,b'⟩ := a.paired_at mid k z.built f.aligned f.upright o u hit tree v
  obtain ⟨rank,_,q,space,sorted⟩ := sort τ C b.rim b.decked b.raised b.core
  refine ⟨C',rank,b',q,?_⟩
  have l : n ≤ 53000*(n+1) := by omega
  have m := number.trans l
  unfold joined coreFace rimPos at space ⊢
  refine ⟨?_,sorted.move (fun d i => a.assigned b b' (socket sel d i))
    (cost.scale.mono l) ((slots_cost Markers).mono m) (fun i => (q i).mono m)
    (by linarith only [z.big]) (agree.mono ((spacingBudget n).trans budget))⟩
  exact Spacing.move (slot := socket sel) space (a.assigned b b') (cost.scale.mono l)
    ((slots_cost Markers).mono m) (fun i => (q i).mono m) (agree.mono ((spacingBudget n).trans budget))

end VertexDecision.Cap.Pins.Parameters
