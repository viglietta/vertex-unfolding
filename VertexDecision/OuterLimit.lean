import VertexDecision.SlotSeparation

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare WallLine Slice Filter _root_.Topology

variable {V T P I : Type} (L : Outline V T P) (special : P) (low : V → V2)
variable (F : Filter I) (X : I → V → V2) (M : I → Bool → P → Bool → V2)

structure Approaches : Prop where
  base : ∀ v, Tendsto (fun i => X i v) F (𝓝 (low v))
  slot : ∀ b p k, let w := host special b p
    Tendsto (fun i => M i b p k) F
      (𝓝 (if b then low (L.endAt w) else low (L.startAt w)))

namespace Approaches
variable {L special low F X M}
variable (G : L.Approaches special low F X M)
include G

theorem score (n : V2) (v : V) :
    Tendsto (fun i => dot2 n (X i v)) F (𝓝 (dot2 n (low v))) :=
  (show Continuous (dot2 n) by unfold dot2; fun_prop).continuousAt.tendsto.comp (G.base v)

variable [Fintype P]

theorem outer {w : Option P} {n : V2} {c : ℝ}
    (pos : ∀ i ∈ L.pairAt (L.wall w), c < dot2 n (low i)) :
    ∀ᶠ i in F, ∀ x, L.beyondSide special (X i) (M i) w x → c < dot2 n x := by
  have test : ∀ᶠ i in F, ∀ b p k, host special b p = w → c < dot2 n (M i b p k) := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun p => eventually_all.mpr fun k => ?_
    by_cases eq : host special b p = w
    · subst w
      have cts : Continuous (dot2 n) := by unfold dot2; fun_prop
      have t := cts.continuousAt.tendsto.comp (G.slot b p k)
      have a := t.eventually (lt_mem_nhds (by
        split
        · exact pos _ (by simp [pairAt,endAt])
        · exact pos _ (by simp [pairAt,startAt])))
      exact a.mono fun _ hit _ => hit
    · exact Eventually.of_forall fun _ p => (eq p).elim
  have p := (G.score n (L.startAt w)).eventually (lt_mem_nhds (pos _ (by simp [pairAt,startAt])))
  have q := (G.score n (L.endAt w)).eventually (lt_mem_nhds (pos _ (by simp [pairAt,endAt])))
  filter_upwards [test,p,q] with i h l k x o
  refine Outside.test o n c l.le k.le (.inl l) ?_
  rintro _ ⟨b,q,j,e,rfl⟩
  exact h b q j e

variable (o : L.Oriented low) (simple : L.Simple) (mesh : L.LowMesh low)
include o simple mesh

def Safe (L : Outline V T P) (special : P) (Y : V → V2) (m : Bool → P → Bool → V2) :=
  L.Oriented Y ∧ L.LowMesh Y ∧ L.Spread special Y m

theorem avoid [Finite V] [Finite T] (w : Option P) (s : Side T) :
    ∀ᶠ i in F, Safe L special (X i) (M i) → ∀ x, L.beyondSide special (X i) (M i) w x →
      x ∉ convexHull ℝ (X i '' L.block s) := by
  by_cases left : L.startAt w ∈ L.block s
  · exact Eventually.of_forall fun _ k _ u t =>
      k.2.2.avoid_start k.2.1 k.1 simple u t left
  by_cases right : L.endAt w ∈ L.block s
  · exact Eventually.of_forall fun _ k _ u t =>
      k.2.2.avoid_end k.2.1 k.1 simple u t right
  have dis : ∀ i ∈ L.pairAt (L.wall w), i ∉ L.block s := by
    intro i e
    rcases Set.mem_insert_iff.mp e with rfl|e
    · exact left
    rw [Set.mem_singleton_iff.mp e]
    exact right
  obtain ⟨n,c,p,q⟩ := pair_block o simple mesh dis
  have right' : ∀ᶠ i in F, ∀ v ∈ L.block s, dot2 n (X i v) < c := by
    refine eventually_all.mpr fun v => ?_
    by_cases e : v ∈ L.block s
    · exact ((G.score n v).eventually (gt_mem_nhds (q v e))).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (e h).elim
  filter_upwards [G.outer p,right'] with i t f _ x k m
  exact lt_asymm (t _ k) (low_strict f m)

theorem pair (w d : Option P) :
    ∀ᶠ i in F, Safe L special (X i) (M i) → ∀ x, w ≠ d →
      L.beyondSide special (X i) (M i) w x → ¬L.beyondSide special (X i) (M i) d x := by
  by_cases e : w = d
  · exact Eventually.of_forall fun _ _ _ k => (k e).elim
  by_cases a : L.succ w = d
  · exact Eventually.of_forall fun _ k _ _ p q => k.2.2.gap q a p
  by_cases b : L.succ d = w
  · exact Eventually.of_forall fun _ k _ _ p q => k.2.2.gap p b q
  have dis : ∀ i ∈ L.pairAt (L.wall w), i ∉ L.pairAt (L.wall d) := by
    intro i
    simp only [pairAt,Set.mem_insert_iff,Set.mem_singleton_iff,L.follow]
    rintro (k|k) (m|m) <;> have t := L.unique (k.symm.trans m)
    · exact e t
    · exact b t.symm
    · exact a t
    · have inj := L.perm.injective
      exact e (inj t)
  obtain ⟨n,c,p,q⟩ := pair_apart o simple mesh dis
  have q' (i) (m : i ∈ L.pairAt (L.wall d)) : -c < dot2 (-n) (low i) := by
    rw [show dot2 (-n) (low i) = -dot2 n (low i) by simp [dot2];ring]
    exact neg_lt_neg (q i m)
  filter_upwards [G.outer p,G.outer q'] with h t u _ x _ k m
  have neg := u _ m
  rw [show dot2 (-n) x = -dot2 n x by simp [dot2];ring] at neg
  exact lt_asymm (t x k) (neg_lt_neg_iff.mp neg)

theorem clear [Finite V] [Finite T] :
    ∀ᶠ i in F, Safe L special (X i) (M i) → L.Exterior special (X i) (M i) := by
  have a := eventually_all.mpr fun w => eventually_all.mpr fun s =>
    G.avoid o simple mesh w s
  have b := eventually_all.mpr fun w => eventually_all.mpr fun d =>
    G.pair o simple mesh w d
  filter_upwards [a,b] with i x y t
  exact ⟨fun w s => x w s t,fun w d => y w d t⟩

end Approaches
end VertexDecision.Cap.Outline
