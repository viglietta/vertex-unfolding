import VertexDecision.UniversalSealStable

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Branches Filter _root_.Topology StrictTree UniversalWrite
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {g : R → V2}

structure Clean (A : Pins U K R) (C g : R → V2) : Prop where
  rigid : ∀ x y, A.owner x = A.owner y → sq2 (g x - g y) = sq2 (C x - C y)
  direct : A.ConvexRows g
  pin : ∀ k, g (A.pin (.inl k)) = g (A.pin (.inr k))
  joined : ∀ k, A.printFace g (A.graph.left k) ∩ A.printFace g (A.graph.right k) =
    {g (A.pin (.inl k))}
  gap : ∀ i j, i ≠ j → ¬ A.graph.Adj i j → Disjoint (A.printFace g i) (A.printFace g j)

def releases (A : Pins U K R) (s : U → Stage) (g : R → V2) (i j : U) :=
  ∀ᶠ t : ℝ in 𝓝[>] 0, Disjoint (A.printFace (A.motion s g t) i) (A.printFace (A.motion s g t) j)

structure SetUp (A : Pins U K R) (C : R → V2) (s : U → Stage) (g : R → V2) : Prop where
  rigid : ∀ x y, A.owner x = A.owner y → sq2 (g x - g y) = sq2 (C x - C y)
  direct : A.ConvexRows g
  pin : ∀ k, g (A.pin (.inl k)) = g (A.pin (.inr k))
  joined : ∀ k, A.printFace g (A.graph.left k) ∩ A.printFace g (A.graph.right k) =
    {g (A.pin (.inl k))}
  phases : ∀ k, Stage.Joint (s (A.graph.left k)) (s (A.graph.right k)) (g (A.pin (.inl k)))
  gap : ∀ i j, i ≠ j → ¬ A.graph.Adj i j → A.releases s g i j

variable {s : U → Stage} {C : R → V2} {t : ℝ} {P : Turn → Prop}

theorem SetUp.faces (v : A.SetUp C s g) (h : ∀ i, Stage.Works t P (s i)) :
    A.ConvexRows (A.motion s g t) := by
  intro x y e a b
  simp only [motion,A.stays,← e,Cell.turn,(h _).det]
  exact v.direct _ _ e a b

theorem SetUp.saved (v : A.SetUp C s g) (h : ∀ i, Stage.Works t P (s i)) (k : K) :
    A.motion s g t (A.pin (.inl k)) = A.motion s g t (A.pin (.inr k)) := by
  rw [motion,motion,A.first,A.second,← v.pin]
  exact (v.phases k).saved (h _) (h _)

theorem SetUp.polished [Finite U] [Finite K] [Fintype R] (v : A.SetUp C s g) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ P, (∀ i, Stage.Works t P (s i)) → A.Clean C (A.motion s g t) := by
  have hp (k : K) := seam_stable s v.direct (v.pin k) (by rw [A.first,A.second]; exact v.joined k)
  have sep (i j : U) : ∀ᶠ t : ℝ in 𝓝[>] 0, i ≠ j → ¬ A.graph.Adj i j →
      Disjoint (A.printFace (A.motion s g t) i) (A.printFace (A.motion s g t) j) := by
    by_cases e : i ≠ j ∧ ¬ A.graph.Adj i j
    · exact (v.gap _ _ e.1 e.2).mono fun _ d _ _ => d
    exact Eventually.of_forall fun _ m n => (e ⟨m,n⟩).elim
  filter_upwards [eventually_all.mpr hp,eventually_all.mpr (fun i => eventually_all.mpr (sep i))]
    with t joints apart
  intro P h
  refine ⟨?_,v.faces h,v.saved h,?_,apart⟩
  · intro x y e
    rw [motion,motion,e,(h _).rigid,v.rigid _ _ e]
  intro k
  simpa only [A.first,A.second] using joints k (v.faces h) (v.saved h k)

theorem SetUp.realize [Finite U] [Finite K] [Fintype R] (v : A.SetUp C s g) :
    ∃ y, A.Clean C y := by
  have close := eventually_all.mpr fun i => (s i).works_near (show (0:ℝ) < 1 by norm_num)
  obtain ⟨t,f,p⟩ := (v.polished.and (close.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,f _ p⟩

end VertexDecision.Cap.Pins
