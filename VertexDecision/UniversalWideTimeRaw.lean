import VertexDecision.UniversalWideTimeStitch

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline Patch DiskSection Parameters
open scoped Classical
set_option synthInstance.maxSize 16384
variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]
def RawRun (A : Pins U K R) (task : Prop) (n : ℕ) {j : A.Tile} (sel : Nonroot j → Fin 3)
    (G : Links A.Tile (Nonroot j)) (order : Ordinary A.WallIndex sel → Bool)
    (v : CoreV (Plates.Belt R) A.WallIndex A.Bottom sel → V3) (M t : ℝ) :=
  ∃ which L rank,
    A.plan.Parameters A.plates.special sel order A.foundation A.tile_count
      v tipIndex which G M (slots (UnitDisk A.WallIndex sel)) t (4*L) rationals rank ∧
    Prices n v M (slots (UnitDisk A.WallIndex sel)) t rank ∧
    (∃ c, A.congruent c (outlineFloor v) ∧ (A.Paper c ↔ task)) ∧
    8*(1 + 4*L) ≤ t ∧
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

theorem Executed.raw_ready {task : Prop} {b : R → V2}
    (a0 : D.Executed X pos δ w S B L M ε ρ h ν depth d r τ)
    (z : D.Tuned X pos δ w sel B L M t ε ρ) (hit : A.plan.Hits G sel) (tree : G.Tree)
    (bound : 1 ≤ B)
    (cong : A.congruent b (pos d)) (back : A.Paper b → task) (front : task → A.Paper b)
    (costM : SmallRat n M) (costT : SmallRat n t) (count : Nat.card Markers+1 ≤ n)
    {Y : CoreV (Plates.Belt R) A.WallIndex A.Bottom sel → V3}
    (eq : ∀ C, D.Deck X pos δ S h ν depth d r τ C → ∀ y, Y y = assign (pos d) V C y)
    (points : ∀ C, D.Deck X pos δ S h ν depth d r τ C → ∀ y,
      SmallRat3 n (assign (pos d) V C y)) :
    A.RawRun task n sel G S.order Y M t := by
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
  refine ⟨which,L,rank,ready,price,⟨b,cong,back,front⟩,?_,ord⟩
  linarith only [z.long,bound]

end VertexDecision.Cap.Pins.Parameters


namespace VertexDecision.Cap.Pins
open Flare Tilt
open scoped Classical
variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    (A : Pins U K R)

structure RawData (task : Prop) (n : ℕ) (C M : R → P2) (F : U → P2) (w : U → ℝ) : Prop where
  size : ∀ u, Flags.mass (A.plates.uses u) ≤ 18
  original : ∀ i, SmallRat2 n (real2 (C i))
  rotated : ∀ i, SmallRat2 n (real2 (M i))
  width : ∀ u, SmallRat n (w u)
  normal : ∀ u, SmallRat2 (frameBits n (Fintype.card R) (Fintype.card U)) (real2 (F u))
  upright : A.UprightFamily (A.view M F) (A.solid M F) scale w
  wide : ∀ u, ExceedsWidth (A.nominal M u) (w u)
  same : ∀ d, A.congruent (real2 ∘ C) (A.solid M F d)
  extract : A.Paper (real2 ∘ C) → task
  provide : task → A.Paper (real2 ∘ C)


end VertexDecision.Cap.Pins
open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


section
variable {U K R : Type}
def sidePort (A : Pins U K R) : A.WallIndex := A.plates.faceLabel
end

theorem portT (s : PinsTime w pU pK e a r k) :
    Fast w (fun x => Print.wall (a x) (e x) (sidePort (a x))) :=
  (s.back.get s.root).pair (Fast.const (VertexMachine.key (0:Fin 4)))

end VertexDecision.Universal.WideTime
