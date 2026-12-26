import VertexDecision.UniversalCompassLocal

noncomputable section
namespace VertexDecision.Universal.Compass
open Flare Tilt VertexDecision.Dyadic SmallRoot
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Pins Branches

variable {U K R : Type} {A : Pins U K R} {P : A.Ancestry}
    {C M : R → P2} {w : U → ℝ}

variable [Fintype R]

theorem slack (P : A.Ancestry) {n : ℕ} (sizes : ∀ i, SmallRat2 n (real2 (C i)))
    (rot : ∀ i, SmallRat2 n (real2 (M i))) (q : ∀ u, Local P C u (real2 ∘ M))
    (v : U) :
    ∃ r, 0 < r ∧ SmallRat (allowance n) r ∧ Room A C v r ∧
      ∀ x, A.touches x v → extent A (real2 ∘ M) x < r := by
  let l := Finset.univ.filter fun x => A.touches x v
  have many : l.Nonempty :=
    ⟨P.entry v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨_,P.host v,rfl⟩⟩⟩
  obtain ⟨x,f,e⟩ := Finset.exists_max_image l (extent A (real2 ∘ M)) many
  have touch : A.touches x v := (Finset.mem_filter.mp f).2
  obtain ⟨z,g,k⟩ : ∃ z, A.owner z = v ∧
      (A.point z = A.point x ∨ A.point z = A.point (A.along x)) := by
    rcases touch with ⟨z,a,b⟩|⟨z,a,b⟩
    · exact ⟨z,a,.inl b⟩
    exact ⟨z,a,.inr b⟩
  have p := (q _).room x z rfl k
  rw [g] at p
  obtain ⟨a,b,d⟩ := fitRoom sizes rot x p
  exact ⟨_,b,d,a,fun y u => (e _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y,u⟩)).trans_lt
    (lt_add_of_pos_right _ (by unfold increment; positivity))⟩

theorem assemble (P : A.Ancestry) {n : ℕ} (sizes : ∀ i, SmallRat2 n (real2 (C i)))
    (rot : ∀ i, SmallRat2 n (real2 (M i))) (q : ∀ u, Local P C u (real2 ∘ M))
    (h : A.ConvexRows (real2 ∘ C)) (g : A.ConvexRows (real2 ∘ M)) (m : A.Same C M) :
    A.Descends M ∧ A.DistinctX (real2 ∘ M) ∧
      ∃ w, Prototype P M w ∧ ∀ v, SmallRat (allowance n) (w v) := by
  choose w pos bound room fit using slack P sizes rot q
  refine ⟨(q _).desc rfl,fun x y e => (q _).separate x y e rfl,w,
    ⟨g,?_,fun u => ⟨pos u,sufficient P h g m (room u) (pos u)⟩,fun x v => fit v x⟩,bound⟩
  exact fun v a x b ne => (q v).first _ _ (P.host v) b ne.symm ⟨a,rfl⟩

end VertexDecision.Universal.Compass
