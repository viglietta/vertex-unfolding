import VertexDecision.UniformSpin

noncomputable section
namespace VertexDecision.Cap.Pins.Catalog
open Flare Tilt
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {C : R → P2} {w : U → ℝ} {P : A.Ancestry}
    (X : Finset P2) (W : Finset ℝ)

theorem coordinate_size :
    ∃ n, ∀ x ∈ X, SmallRat2 n (real2 x) := by
  choose k a using fun x : X => SmallRat.rat x.val.1
  choose l b using fun x : X => SmallRat.rat x.val.2
  refine ⟨Finset.univ.sup (fun x => k x + l x),?_⟩
  intro x h
  let z : X := ⟨x,h⟩
  have e := Finset.le_sup (f:=fun x => k x + l x) (Finset.mem_univ z)
  exact ⟨(a z).mono (le_trans (Nat.le_add_right _ _) e),
    (b z).mono (le_trans (Nat.le_add_left _ _) e)⟩

theorem width_size (h : ∀ b ∈ W, ScalarQ b) :
    ∃ n, ∀ b ∈ W, SmallRat n b := by
  choose q e using fun x : W => h x.val x.property
  choose k a using fun x : W => SmallRat.rat (q x)
  refine ⟨Finset.univ.sup k,?_⟩
  intro b hb
  let z : W := ⟨b,hb⟩
  exact (show (q z:ℝ) = b from e z) ▸ (a z).mono (Finset.le_sup (f:=k) (Finset.mem_univ z))

structure Config (n : ℕ) (q B : ℚ) : Prop where
  rot : GoodSpin X W q
  supports : Limits (X.image (spin q)) B
  before : ∀ x ∈ X, SmallRat2 n (real2 x)
  after : ∀ x ∈ X, SmallRat2 n (real2 (spin q x))
  width : ∀ b ∈ W, SmallRat n b
  slope : SmallRat n (B:ℝ)
  rotation : SmallRat n (q:ℝ)

theorem prepare (h : ∀ b ∈ W, ScalarQ b) : ∃ n q B, Config X W n q B := by
  obtain ⟨q,r⟩ := spin_exists X W
  obtain ⟨B,s⟩ := limited (X.image (spin q))
  obtain ⟨a,t⟩ := coordinate_size X
  obtain ⟨b,u⟩ := coordinate_size (X.image (spin q))
  obtain ⟨c,w⟩ := width_size W h
  obtain ⟨d,f⟩ := SmallRat.rat B
  obtain ⟨e,g⟩ := SmallRat.rat q
  exact ⟨a+b+c+d+e,q,B,r,s,fun p h => (t p h).mono (by omega),fun p h =>
    (u _ (Finset.mem_image.mpr ⟨p,h,rfl⟩)).mono (by omega),
    fun i l => (w i l).mono (by omega),f.mono (by omega),g.mono (by omega)⟩

variable [Fintype U] [Fintype K] [Fintype R]
variable {X W} {n : ℕ} {q B : ℚ}

theorem Config.drawing (t : Config X W n q B)
    (prot : Prototype P C w) (a : ∀ i, C i ∈ X) (b : ∀ u, w u ∈ W) :
    ∃ F : U → P2,
      (∀ i, SmallRat2 (frameBits n (Fintype.card R) (Fintype.card U)) (real2 (F i))) ∧
      A.UprightFamily (A.view (spun C q) F) (A.solid (spun C q) F) scale w ∧
      ∀ d, A.congruent (real2 ∘ C) (A.solid (spun C q) F d) := by
  obtain ⟨r,g⟩ := rotate X W t.rot prot a b
  obtain ⟨N,ok⟩ := provide (X.image (spin q)) t.supports
    (fun i => Finset.mem_image.mpr ⟨C i,a i,rfl⟩) r.faces g
  have pos : 0 < margin R B := by
    exact_mod_cast (lt_trans (show (0:ℝ) < B by
      exact_mod_cast zero_lt_one.trans ok.pos) (margin_big (R:=R)))
  let F := P.frame (margin R B) pos (guide (real2 ∘ spun C q) N B)
  have H := directions_at g r.incoming ok pos
  have d : A.Drawing (A.view (spun C q) (Band.normal ∘ F) 0) :=
    ⟨picture_side F r.faces,H.separate⟩
  refine ⟨Band.normal ∘ F,fun i => P.normal_cost t.slope pos i,
    A.ready_family _ _ _ ⟨d,r.width,r.span⟩
      (fun i => g i _ (A.stays i).symm (A.plates.next_ne i).symm),?_⟩
  intro z x y e
  rw [A.solid_distance _ _ _ _ _ e,spun,spun,spin_cast,spin_cast,spin_isometry]
  rfl

end VertexDecision.Cap.Pins.Catalog
