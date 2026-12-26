import VertexDecision.DisjointLow

noncomputable section
namespace VertexDecision.Cap
open Flare Plane Cell Filter _root_.Topology

namespace Blocks

variable {Z F V W : Type} {A : Blocks Z F V W} {Y : V → V2}

theorem CleanPlan.inj (h : A.CleanPlan Y) (all : Function.Surjective A.start) :
    Function.Injective Y := by
  intro a b eq
  obtain ⟨z,rfl⟩ := all a
  obtain ⟨w,rfl⟩ := all b
  by_cases k : A.block z = A.block w
  · exact congrArg A.start (h.1.distinct k eq)
  obtain ⟨⟨f,_,l,r⟩,_⟩ := (h.2 _ _ k).elim (fun e => e.cut h.1) (fun e => e.cut)
  have p := l (A.start z) ⟨_,rfl,rfl⟩
  have q := r (A.start w) ⟨_,rfl,rfl⟩
  rw [eq] at p
  exact h.1.injective _ (p.2 (le_antisymm q.1 p.1)) ⟨_,rfl,rfl⟩ eq

variable {I : Type} {L : Filter I} {P : I → V → V2} [Finite Z] [Finite F]

theorem CleanPlan.keep (h : A.CleanPlan Y)
    (p : ∀ v, Tendsto (fun i => P i v) L (𝓝 (Y v))) :
    ∀ᶠ i in L, A.CleanPlan (P i) := by
  apply Eventually.and
  · refine eventually_all.mpr fun z => eventually_all.mpr fun w => ?_
    by_cases q : A.block z = A.block w ∧ w ≠ z ∧ w ≠ A.next z
    · have l : Tendsto (fun i => Cell.turn (A.Located (P i) z)
          (A.Located (P i) (A.next z)) (A.Located (P i) w)) L
          (𝓝 (Cell.turn (A.Located Y z) (A.Located Y (A.next z)) (A.Located Y w))) := by
        unfold Cell.turn det Located
        exact (((p _).sub (p _)).fst_nhds.mul ((p _).sub (p _)).snd_nhds).sub
          (((p _).sub (p _)).snd_nhds.mul ((p _).sub (p _)).fst_nhds)
      exact (l.eventually (lt_mem_nhds (h.1 _ _ q.1 q.2.1 q.2.2))).mono fun _ e _ _ _ => e
    · exact Eventually.of_forall fun _ a b c => (q ⟨a,b,c⟩).elim
  · refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    by_cases q : u=v
    · exact Eventually.of_forall fun _ n => (n q).elim
    rcases h.2 u v q with s|⟨n,c,l,r⟩
    · exact Eventually.of_forall fun _ _ => .inl s
    have score (z : Z) : Tendsto (fun i => dot2 n (A.Located (P i) z)-c) L
        (𝓝 (dot2 n (A.Located Y z)-c)) := by
      unfold dot2 Located
      exact (((p _).fst_nhds.const_mul _).add ((p _).snd_nhds.const_mul _)).sub_const _
    have left : ∀ᶠ i in L, ∀ z, A.block z=u → 0 < dot2 n (A.Located (P i) z)-c := by
      refine eventually_all.mpr fun z => ?_
      by_cases e : A.block z=u
      · exact ((score z).eventually (lt_mem_nhds (l z e))).mono fun _ a _ => a
      · exact Eventually.of_forall fun _ k => (e k).elim
    have right : ∀ᶠ i in L, ∀ z, A.block z=v → dot2 n (A.Located (P i) z)-c < 0 := by
      refine eventually_all.mpr fun z => ?_
      by_cases e : A.block z=v
      · exact ((score z).eventually (gt_mem_nhds (r z e))).mono fun _ a _ => a
      · exact Eventually.of_forall fun _ k => (e k).elim
    exact (left.and right).mono fun _ a _ => .inr ⟨n,c,a⟩

end Blocks

namespace Pins
open Plates

variable {U K R : Type} {A : Pins U K R} {Y : Belt R → V2}
variable [Fintype R]

theorem grid_range (p : A.Tile) :
    Set.range (fun i => A.plan.base (i,p)) = A.grid.triangle p := by
  ext v
  simp only [Set.mem_range,Blocks.triangle,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem tiles_meet (h : A.grid.CleanPlan Y) (p q : A.Tile) (x : V2)
    (a : x ∈ convexHull ℝ (Set.range (fun i => Y (A.plan.base (i,p)))))
    (b : x ∈ convexHull ℝ (Set.range (fun i => Y (A.plan.base (i,q))))) :
    x ∈ convexHull ℝ (Y '' (Set.range (fun i => A.plan.base (i,p)) ∩
      Set.range (fun i => A.plan.base (i,q)))) := by
  rw [grid_range,grid_range]
  apply h.triangles _ _ x
  · rw [← grid_range,← Set.range_comp]
    exact a
  · rw [← grid_range,← Set.range_comp]
    exact b

end Pins
end VertexDecision.Cap
