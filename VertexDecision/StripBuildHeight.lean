import VertexDecision.StripBuildSide

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare DiskSection Links
open scoped Classical
set_option synthInstance.maxSize 16384

variable {V T P B U : Type} {r : T} {L : Outline V T P} {special : P}
    {sel : Nonroot r → Fin 3} {order : Ordinary P sel → Bool}
    [Fintype P] [Fintype T] [Fintype U]
    {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
    {pos : CoreV V P B sel → V3}
    {slotEnd : Bool → P → Fin 3} {which : Ordinary P sel → Row → Bool → Bool}
    {G : Links T (Nonroot r)}
    {M q t δ : ℝ} {K : Subfield ℝ} {rank : UnitDisk P sel → ℝ}

theorem Parameters.given_heights
    (p : L.Parameters special sel order C count pos slotEnd which G M q t δ K rank)
    (height : UnitDisk P sel → ℝ) (positive : ∀ i, 0 < height i) (exact : ∀ i, height i ∈ K) :
    ∃ b : Batch (UnitDisk P sel),
      b.Valid M q (L.coreFace special sel order C count pos) (rimPos sel pos) rank ∧
      b.t = height ∧
      (∀ i, ∃ j : Fin 29, b.W i = (b.chart i).candidate q (1000*M*height i) j) ∧
      (∀ x, Over K (install sel pos b x)) := by
  obtain ⟨σ,c,h⟩ := p.space.field p.core.frame p.scale p.many p.ranks (fun _ _ => p.positions _)
  let H := fun i => 1000*M*height i
  have high (i) : height i < H i := by
    unfold H
    exact lt_mul_of_one_lt_left (positive i) (by linarith only [p.space.big])
  have possible (i) := (c i).grid_avoids (positive i) (high i)
    (by linarith only [(h i).1.valid.many] : 0 < q)
  choose j ok using possible
  let b : Batch (UnitDisk P sel) := ⟨σ,c,height,fun i => (c i).candidate q (H i) (j i)⟩
  have valid : b.Valid M q (L.coreFace special sel order C count pos) (rimPos sel pos) rank :=
    ⟨p.space,fun i => (h i).1,positive,fun i => ⟨H i,high i,j i,rfl,ok i⟩⟩
  have inside (i) : H i ∈ K :=
    K.mul_mem (K.mul_mem (by exact_mod_cast natCast_mem K 1000) p.scale) (exact i)
  exact ⟨b,valid,rfl,fun i => ⟨j i,rfl⟩,
    installed_over b p.positions (fun i => (h i).2) exact
      (fun i => (h i).2.tip p.many (inside i) (j i))⟩

end VertexDecision.Cap.Outline

namespace VertexDecision.Cap.Pins
open Flare Outline Parameters DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 700000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {δ : ℝ → ℝ} {w : U → ℝ}

structure StripCore (A : Pins U K R) where
  sel : Nonroot A.strip.root → Fin 3
  G : Links A.Tile (Nonroot A.strip.root)
  tree : G.Tree
  order : Ordinary A.WallIndex sel → Bool
  p : CoreV (Low (R:=R)) A.WallIndex A.Bottom sel → V3
  M : ℝ
  q : ℝ
  t : ℝ
  L : ℝ
  which : Ordinary A.WallIndex sel → Row → Bool → Bool
  rank : UnitDisk A.WallIndex sel → ℝ
  ready : A.strip.Parameters A.sideLabel sel order A.stripBase A.tile_count
    p tipIndex which G M q t (4*L) rationals rank

theorem UprightFamily.strip_prepare (up : A.UprightFamily X pos δ w) (B : ℝ) :
    ∃ (c : A.StripCore) (d : ℝ),
      ScalarQ d ∧ outlineFloor c.p = pos d ∧ A.Upright (X d) (pos d) (δ d) w ∧
      8*(B+4*c.L) ≤ c.t := by
  obtain ⟨G,sel,tree,hit,_⟩ := A.strip.generate A.sideLabel A.tile_count
  obtain ⟨d,o,p,M,q,t,L,which,rank,a,e,u,h,s⟩ :=
    StripSide.Cap.Pins.UprightFamily.equip up B hit tree
  exact ⟨⟨sel,G,tree,o,p,M,q,t,L,which,rank,s⟩,d,a,e,u,h⟩

end VertexDecision.Cap.Pins
