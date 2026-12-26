import VertexDecision.SignedDirections
noncomputable section
namespace VertexDecision.Cap.Pins.Catalog
open Flare Tilt Scan
open scoped Classical

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] [DecidableEq R] [DecidableEq U]
    {A : Pins U K R} {C : R → P2} {w : U → ℝ} {P : A.Ancestry}
    {X : Finset P2} {W : Finset ℝ} {n : ℕ} {q B : ℚ}

theorem Config.scanned (t : Config X W n q B)
    (prot : Prototype P C w) (a : ∀ i, C i ∈ X) (b : ∀ u, w u ∈ W) :
    let F := Scan.normals A.owner (spun C q) (signs (X.image (spin q))) B P.root P.prev P.port
    (∀ i, SmallRat2 (frameBits n (Fintype.card R) (Fintype.card U)) (real2 (F i))) ∧
      A.UprightFamily (A.view (spun C q) F) (A.solid (spun C q) F) scale w ∧
      ∀ d, A.congruent (real2 ∘ C) (A.solid (spun C q) F d) := by
  obtain ⟨r,g⟩ := rotate X W t.rot prot a b
  obtain ⟨N,ok,eq⟩ := signed_direction (C := spun C q) (X.image (spin q)) t.supports
    (fun i => Finset.mem_image.mpr ⟨C i,a i,rfl⟩) r.faces g
  have pos : 0 < margin R B := by
    exact_mod_cast (lt_trans (show (0:ℝ) < B by
      exact_mod_cast zero_lt_one.trans ok.pos) (margin_big (R:=R)))
  let F := P.frame (margin R B) pos (guide (real2 ∘ spun C q) N B)
  have H := directions_at g r.incoming ok pos
  have d : A.Drawing (A.view (spun C q) (Band.normal ∘ F) 0) :=
    ⟨picture_side F r.faces,H.separate⟩
  have same : Scan.normals A.owner (spun C q) (signs (X.image (spin q))) B P.root P.prev P.port =
      Band.normal ∘ F := by
    funext u
    unfold Scan.normals
    rw [eq]
    erw [bands_eq P _ pos _ _ (level_small P u)]
    rfl
  dsimp only
  rw [same]
  refine ⟨fun i => P.normal_cost t.slope pos i,
    A.ready_family _ _ _ ⟨d,r.width,r.span⟩
      (fun i => g i _ (A.stays i).symm (A.plates.next_ne i).symm),?_⟩
  intro z x y e
  rw [A.solid_distance _ _ _ _ _ e,spun,spun,spin_cast,spin_cast,spin_isometry]
  rfl

end VertexDecision.Cap.Pins.Catalog
