import VertexDecision.SweepClock
import VertexDecision.Bounded
import VertexDecision.InputFit

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline Patch DiskSection Parameters
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]

def ReadyRun (A : Pins U K R) (task : Prop) (n : ℕ) {j : A.Tile} (sel : Nonroot j → Fin 3)
    (G : Links A.Tile (Nonroot j)) (order : Ordinary A.WallIndex sel → Bool)
    (v : CoreV (Plates.Belt R) A.WallIndex A.Bottom sel → V3) (M t : ℝ) :=
  ∃ which L rank,
    A.plan.Parameters A.plates.special sel order A.foundation A.tile_count
      v tipIndex which G M (slots (UnitDisk A.WallIndex sel)) t L rationals rank ∧
    Prices n v M (slots (UnitDisk A.WallIndex sel)) t rank ∧
    (A.Original sel v ↔ task) ∧
    (A.Original sel v → Starting (splitEdge A.plates.special sel)
      (A.plan.coreFace A.plates.special sel order A.foundation A.tile_count v)
      (A.plan.pin A.plates.special sel order v tipIndex which) t M) ∧
    SortedBy M (rimPos sel v) rank

end VertexDecision.Cap.Pins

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


theorem Executed.ready {task : Prop} {b : R → V2}
    (a0 : D.Executed X pos δ w S B L M ε ρ h ν depth d r τ)
    (z : D.Tuned X pos δ w sel B L M t ε ρ) (hit : A.plan.Hits G sel) (tree : G.Tree)
    (bound : 1 ≤ B)
    (cong : A.congruent b (pos d)) (back : A.Paper b → task) (front : task → A.Western b B)
    (costM : SmallRat n M) (costT : SmallRat n t) (count : Nat.card Markers+1 ≤ n)
    {Y : CoreV (Plates.Belt R) A.WallIndex A.Bottom sel → V3}
    (eq : ∀ C, D.Deck X pos δ S h ν depth d r τ C → ∀ y, Y y = assign (pos d) V C y)
    (points : ∀ C, D.Deck X pos δ S h ν depth d r τ C → ∀ y,
      SmallRat3 n (assign (pos d) V C y)) :
    A.ReadyRun task n sel G S.order Y M t := by
  obtain ⟨a,C,rank,deck,q,m,ord⟩ := a0
  have e := funext (eq C deck)
  subst Y
  have mp : 0 < M := by linarith only [z.big]
  have tilt : 0 < DiskArms.tilt M := by unfold DiskArms.tilt; positivity
  have faces := a.signs.facing tilt τ C deck
  obtain ⟨which,cp⟩ := faces.supports deck.decked deck.placed z.built a.aligned a.upright a.safe z.tilt
  have env := a.clear z deck
  have coords := points C deck
  have price : Prices n (assign (pos d) V C) M (slots Markers) t rank :=
    ⟨coords,costM,(slots_cost Markers).mono count,costT,fun i => (q i).mono count⟩
  have ready : A.plan.Parameters A.plates.special sel S.order A.foundation A.tile_count
      (assign (pos d) V C) tipIndex which G M (slots Markers) t (4*L) rationals rank := by
    unfold armPin at cp
    unfold joined at env m cp
    have shifted := Shell.Clear.reindex env
    have farther := Shell.range_bound z.far
    exact ⟨deck.core,m,shifted _,farther _,cp,fun i => tip_edge i A.plates.special,
      tree.1,hit,z.scalar,price.many.rational,fun i => (q i).rational,z.height,
      fun y => (coords y).rational⟩
  have yes (p : task) : A.Paper b := by
    obtain ⟨g,hh,_⟩ := front p
    exact ⟨g,hh⟩
  have exchange : A.Original sel (assign (pos d) V C) ↔ task := (original_iff cong).trans ⟨back,yes⟩
  refine ⟨which,4*L,rank,ready,price,exchange,?_,ord⟩
  intro e
  have p := exchange.mp e
  exact deck.placed.launch z.built a.aligned a.upright a.safe (by linarith [a.upper])
    bound a.tall (front p) cong (by linarith [z.big]) env z.long

end VertexDecision.Cap.Pins.Parameters
