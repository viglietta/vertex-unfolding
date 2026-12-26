import VertexDecision.Tuning
import VertexDecision.Reindex
import VertexDecision.DeckRational
import VertexDecision.MapPorts

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare WallLine Outline Patch Filter _root_.Topology Separation Transverse
open scoped Classical
open Plates DiskSection
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} {B L M ε ρ t h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
    {G : Links A.Tile (Nonroot j)} {τ : A.Lift sel} {C : Cladding A.WallIndex sel}
local notation "Markers" => UnitDisk A.WallIndex sel
local notation "Joint" => SurfaceE A.WallIndex sel
local notation "V" => D.platform X pos δ S h ν d r
local notation "Floor" => joined S.order (pos d) V C
local notation "RimAt" => rimPos sel (assign (pos d) V C)
local notation "Cut" => splitEdge A.plates.special sel

structure Fixed (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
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
  place : D.Mountable X pos δ S M h ν depth d r
  exact : ScalarQ d → A.Exact (X d) (pos d) (δ d)
  exists_deck : ∃ t : A.Lift sel, ∃ c : Cladding A.WallIndex sel,
    D.Deck X pos δ S h ν depth d r t c

theorem Tuned.fix (z : D.Tuned X pos δ w sel B L M t ε ρ)
    (f : D.Prepared X pos S) (hit : A.plan.Hits G sel) (tree : G.Tree) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ᶠ depth : ℝ in 𝓝[>] 0,
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, D.Fixed X pos δ w S B L M ε ρ h ν depth d r := by
  have a := z.built
  have lt : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1/4 :=
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num) : ∀ᶠ d in 𝓝 (0:ℝ), d < 1/4).filter_mono nhdsWithin_le_nhds
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  filter_upwards [a.mountable f z.big,a.overlay f,a.readySafe z.small,
    a.readyCluster,a.readySpacing z.slack z.leρ,lt] with h m o s cl fit l
  filter_upwards [m,o] with ν ms os
  filter_upwards [ms,lt,self_mem_nhdsWithin] with depth ma t dp
  filter_upwards [ma,os,s,cl,fit,a.ready,a.keeps,(a.folds z.bend).filter_mono le,
    tall_limit a.family z.high,(z.bounded.varies a.family).filter_mono le]
    with d b c y f0 e u k bend tall bound
  filter_upwards [b,c,y,f0,e,lt,self_mem_nhdsWithin] with r mounted ov sa cluster fixed lr rp
  refine ⟨u.1,k,tall,bound,l,sa,fixed,ov.2.2,mounted,fun q => (u.2.2 q).1,?_⟩
  exact a.deck f k u.1 ov.2.1 rp lr l dp (by linarith) cluster ov.2.2 bend hit tree

theorem Fixed.clear (a : D.Fixed X pos δ w S B L M ε ρ h ν depth d r)
    (z : D.Tuned X pos δ w sel B L M t ε ρ) (b : D.Deck X pos δ S h ν depth d r τ C) :
    Shell.Clear M (4*L) Floor RimAt Cut := by
  have box := b.placed.bounded b.levels b.decked a.overlay a.aligned a.safe
    (by linarith [a.upper]) a.range
  have lp : 0 < L := by linarith [a.range.1,abs_nonneg D.H]
  exact b.placed.clear b.core.distinct z.built a.upright z.slack z.leρ a.fit lp box z.gap

theorem Fixed.install (a : D.Fixed X pos δ w S B L M ε ρ h ν depth d r)
    (z : D.Tuned X pos δ w sel B L M t ε ρ) (b : D.Deck X pos δ S h ν depth d r τ C)
    (f : D.Prepared X pos S) (hit : A.plan.Hits G sel) (tree : G.Tree)
    (qh : ScalarQ h) (qn : ScalarQ ν) (qp : ScalarQ depth) (qd : ScalarQ d) (qr : ScalarQ r)
    (faces : Facing A sel S.order V C (DiskArms.tilt M)) :
    ∃ which rank, (∀ e, SmallRat (Nat.card Markers+1) (rank e)) ∧
      A.plan.Parameters A.plates.special sel S.order A.foundation A.tile_count
      (assign (pos d) V C) tipIndex which G M (slots Markers) t (4*L) rationals rank := by
  obtain ⟨which,cp⟩ := faces.supports b.decked b.placed z.built a.aligned a.upright a.safe z.tilt
  obtain ⟨rank,qq,bits,m⟩ := a.place τ C b.rim b.decked b.raised b.core
  have sl : slots Markers ∈ rationals :=
    rationals.add_mem (natCast_mem rationals (Fintype.card Markers)) rationals.one_mem
  have env := a.clear z b
  have points := b.rational z.built f (a.exact qd) qh qn qp qr
  unfold armPin at cp
  unfold joined at env m cp
  have shifted := Shell.Clear.reindex env
  have farther := Shell.range_bound z.far
  refine ⟨which,rank,bits,?_⟩
  constructor
  · exact b.core
  · exact m
  · exact shifted _
  · exact farther _
  · exact cp
  · exact fun i => tip_edge i A.plates.special
  · exact tree.1
  · exact hit
  · exact z.scalar
  · exact sl
  · exact qq
  · exact z.height
  · exact points

end VertexDecision.Cap.Pins.Parameters
