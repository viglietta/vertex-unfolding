import VertexDecision.RootChoice
import VertexDecision.StartingWalls

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare WallLine Branches DiskSection Links

variable {U K R E : Type} {A : Pins U K R} {C : R → V2} {z : A.Bottom → V3}
    {s : E} {walls : Shell.Core U E → V3 → Prop} {pin : End E → V3} {t M B D : ℝ}

theorem Western.attach (h : A.Western C B) (m : A.congruent C z) (s : E)
    (base : ∀ u, walls (.inl u) = A.baseFace z u) :
    ∃ (o : V2) (d : Development (fun u => walls (.inl u))),
      Foothold (Branches.initial walls s) (A.owner A.root) (z (A.point A.root)) o B d ∧
      ∀ u x, walls (.inl u) x → |(d.place u x).1-o.1| ≤ B := by
  obtain ⟨g,h,w⟩ := h
  obtain ⟨f,e⟩ := h.realize m
  have rep (u : U) (p : V3) : walls (.inl u) p ↔ ∃ x, A.owner x = u ∧ z (A.point x) = p := by
    rw [base,base_corner]
  have j (k : K) : f (A.graph.left k) (z (A.point (A.pin (.inl k)))) =
      f (A.graph.right k) (z (A.point (A.pin (.inl k)))) := by
    rw [← A.first,← A.second,e,h.pin,A.joint,e]
  have k (i : K) : ∃ p, walls (.inl (A.graph.left i)) p ∧ walls (.inl (A.graph.right i)) p ∧
      f (A.graph.left i) p = f (A.graph.right i) p :=
    ⟨_,(rep _ _).mpr ⟨_,A.first i,rfl⟩,(rep _ _).mpr ⟨_,A.second i,congrArg z (A.joint i).symm⟩,j i⟩
  have rigid (u : U) (p q : V3) (hp : walls (.inl u) p) (hq : walls (.inl u) q) :
      sq2 (f u p-f u q) = sq3 (p-q) := by
    obtain ⟨x,rfl,rfl⟩ := (rep _ _).mp hp
    obtain ⟨y,hy,rfl⟩ := (rep _ _).mp hq
    rw [e,← hy,e,h.rigid _ _ hy.symm,← m _ _ hy.symm]
  have sep (u v : U) (ne : u ≠ v) :
      Disjoint (_root_.interior (polygon (walls (.inl u)) (f u)))
        (_root_.interior (polygon (walls (.inl v)) (f v))) := by
    rw [base,base,at_corner f e,at_corner f e]
    exact h.apart u v ne
  refine ⟨g A.root,⟨f,rigid,sep,A.graph.Adj,?_⟩,
    ⟨A.tree.1,(rep _ _).mpr ⟨_,rfl,rfl⟩,e _,?_,?_⟩,?_⟩
  · rintro u v ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact k i
    · obtain ⟨p,a,b,eq⟩ := k i
      exact ⟨p,b,a,eq.symm⟩
  all_goals
    intro u x t
    obtain ⟨i,rfl,rfl⟩ := (rep _ _).mp t
    simp only [e]
    first | exact (w i).1 | exact (w i).2.2 | exact (w i).2.1

theorem Western.begin (h : A.Western C B) (m : A.congruent C z)
    (base : ∀ u, walls (.inl u) = A.baseFace z u) (b : 0 ≤ B) (l : 0 ≤ D)
    (g : 8*(B+D) ≤ t) (hi : 0 < M)
    (arms : ∀ i o, ∃ f, Wing (Branches.initial walls s (.inr i)) (z (A.point A.root)) (pin (s,i)) i o B f)
    (short : ∀ i x, Branches.initial walls s (.inr i) x → sq3 (x-z (A.point A.root)) ≤ D^2) :
    Starting s walls pin t M := by
  obtain ⟨o,d,u,v⟩ := h.attach m s base
  exact begin_at _ _ _ b l g hi d u v (fun i => arms i o) short

end VertexDecision.Cap.Pins
