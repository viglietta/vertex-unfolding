import VertexDecision.UniversalSouthTurn

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} {C : R → P2} {w : U → ℝ}
    {P : A.Ancestry}

variable [Fintype R] [Fintype U]

def Same (A : Pins U K R) (C M : R → P2) :=
  ∀ x y, A.owner x = A.owner y →
    sq2 (real2 (M x) - real2 (M y)) = sq2 (real2 (C x) - real2 (C y))

theorem Prototype.fresh (t : Prototype P C w) :
    ∃ M, Prototype P M w ∧ A.DistinctX (real2 ∘ M) ∧ A.Same C M ∧
      (real2 (M A.root)).2 ≠ (real2 (M A.plates.start)).2 := by
  obtain ⟨q,b,g⟩ := t.generic
  obtain ⟨a,z⟩ := g q b le_rfl
  by_cases e : (real2 (spun C q A.root)).2 = (real2 (spun C q A.plates.start)).2
  · obtain ⟨r,f,k⟩ := a.generic
    obtain ⟨a',z'⟩ := k r f le_rfl
    refine ⟨_,a',z',?_,?_⟩
    · intro i j _
      simp only [spun,spin_cast,spin_isometry]
    have d : A.owner A.root = A.owner A.plates.start :=
      (congrArg A.owner (A.along.apply_symm_apply _)).symm.trans (A.stays _)
    have ne : A.root ≠ A.plates.start := fun e => A.plates.next_ne A.plates.start
      ((A.along.apply_symm_apply _).trans e)
    have x := z _ _ d ne
    intro u
    have a : (0:ℝ) < r := by exact_mod_cast f
    apply x
    change (real2 (spin r (spun C q A.root))).2 = (real2 (spin r (spun C q A.plates.start))).2 at u
    rw [spin_cast,spin_cast] at u
    simp only [spin] at u
    rw [e] at u
    exact mul_left_cancel₀ (Tilt.pos a).ne' (add_right_cancel u)
  refine ⟨_,a,z,?_,e⟩
  intro i j _
  simp only [spun,spin_cast,spin_isometry]

theorem Prototype.angled (t : Prototype P C w) (root : P.root = A.owner A.root) :
    ∃ M, Prototype P M w ∧ A.DistinctX (real2 ∘ M) ∧ A.Same C M ∧ A.Descends M := by
  obtain ⟨M,a,z,s,d⟩ := t.fresh
  rcases lt_or_gt_of_ne d with l|l
  · exact ⟨_,a,z,s,l⟩
  obtain ⟨a',z'⟩ := a.spin_root z
  refine ⟨_,a',z',fun x y e => (half_sq _ e).trans (s _ _ e),?_⟩
  have k : A.owner A.plates.start = A.owner A.root :=
    (A.stays A.plates.start).symm.trans (congrArg A.owner (A.along.apply_symm_apply _))
  simpa [Descends,halfTurn,root,k,real2] using l

theorem Prototype.ascending [Fintype K] (t : Prototype P C w) (root : P.root = A.owner A.root) :
    ∃ (M : R → P2) (F : U → P2),
      A.UprightFamily (A.view M F) (A.solid M F) scale w ∧
      (∀ d, A.congruent (real2 ∘ C) (A.solid M F d)) ∧
      (A.solid M F 0 (A.point A.plates.start)).2.2 < (A.solid M F 0 (A.point A.root)).2.2 ∧
      ∀ u, ExceedsWidth (A.nominal M u) (w u) := by
  obtain ⟨M,a,z,s,d⟩ := t.angled root
  obtain ⟨n,u⟩ := draw_tree a.faces z a.incoming
  refine ⟨M,n,A.ready_family _ _ _ ⟨u,a.width,a.span⟩
    (fun i => z i _ (A.stays i).symm (A.plates.next_ne i).symm),?_,down d,fun j => (a.width j).2⟩
  intro d x y e
  exact (A.solid_distance _ _ _ _ _ e).trans (s x y e)

end VertexDecision.Cap.Pins
