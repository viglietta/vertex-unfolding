import VertexDecision.WallStrict

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare WallLine Slice Filter _root_.Topology

variable {V T P : Type} (L : Outline V T P) (special : P) (low : V → V2)
variable (mouth : Bool → P → Bool → V2)

structure Exterior : Prop where
  avoids : ∀ w s x, L.beyondSide special low mouth w x → x ∉ convexHull ℝ (low '' L.block s)
  pairs : ∀ w d x, w ≠ d → L.beyondSide special low mouth w x → ¬L.beyondSide special low mouth d x

variable {L low mouth} {C : Option P → Frame} {α : Option P → ℝ}
variable {a : Option P → V2} {z : Option P → ℝ} (r : ℝ)
variable (g : L.Rising low C α a z)

namespace Rising
variable [Fintype P]
local notation "M" => mouthAt special C α
include g

theorem gap_test {w : Option P} {n : V2} {c : ℝ}
    (pos : ∀ i ∈ L.pairAt (L.wall w), c < dot2 n (low i)) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ y ∈ samples special (M h r) w, c < dot2 n y := by
  have test : ∀ᶠ h : ℝ in 𝓝 0, ∀ b p i, host special b p = w → c < dot2 n (M h r b p i) := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun p => eventually_all.mpr fun i => ?_
    by_cases eq : host special b p = w
    · subst w
      have cts : Continuous (dot2 n) := by unfold dot2; fun_prop
      have t := cts.continuousAt.tendsto.comp (g.limits special (r := r) b p i)
      have k := t.eventually (lt_mem_nhds (by
        split
        · exact pos _ (by simp [pairAt])
        · exact pos _ (by simp [pairAt])))
      exact k.mono fun _ hit _ => hit
    · exact Eventually.of_forall fun _ p => (eq p).elim
  filter_upwards [test] with h ok
  rintro _ ⟨b,p,i,e,rfl⟩
  exact ok b p i e

theorem outer_pos {w : Option P} {n : V2} {c : ℝ}
    (pos : ∀ i ∈ L.pairAt (L.wall w), c < dot2 n (low i)) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ x, L.beyondSide special low (M h r) w x → c < dot2 n x := by
  filter_upwards [g.gap_test special r pos] with h e x o
  have p := pos (L.startAt w) (by simp [pairAt,startAt])
  have q := pos (L.endAt w) (by simp [pairAt,endAt])
  exact Outside.test o n c p.le q.le (.inl p) e

variable (o : L.Oriented low) (simple : L.Simple) (mesh : L.LowMesh low)
include o simple mesh

theorem clear_block [Finite T] (w : Option P) (s : Side T) :
    ∀ᶠ h : ℝ in 𝓝 0, (∀ w, Small (α w) h r) → ∀ x, L.beyondSide special low (M h r) w x →
      x ∉ convexHull ℝ (low '' L.block s) := by
  by_cases left : L.startAt w ∈ L.block s
  · exact Eventually.of_forall fun _ k _ u t =>
      (g.narrow special k).avoid_start mesh o simple u t left
  by_cases right : L.endAt w ∈ L.block s
  · exact Eventually.of_forall fun _ k _ u t =>
      (g.narrow special k).avoid_end mesh o simple u t right
  have dis : ∀ i ∈ L.pairAt (L.wall w), i ∉ L.block s := by
    intro i e
    rcases Set.mem_insert_iff.mp e with rfl|e
    · exact left
    rw [Set.mem_singleton_iff.mp e]
    exact right
  obtain ⟨n,c,p,q⟩ := pair_block o simple mesh dis
  filter_upwards [g.outer_pos special r p] with h t _ x k m
  exact lt_asymm (t _ k) (low_strict q m)

theorem clear_pair (w d : Option P) :
    ∀ᶠ h : ℝ in 𝓝 0, (∀ w, Small (α w) h r) → ∀ x, w ≠ d → L.beyondSide special low (M h r) w x →
      ¬L.beyondSide special low (M h r) d x := by
  by_cases e : w = d
  · exact Eventually.of_forall fun _ _ _ k => (k e).elim
  by_cases a : L.succ w = d
  · exact Eventually.of_forall fun _ k _ _ p q => (g.narrow special k).gap q a p
  by_cases b : L.succ d = w
  · exact Eventually.of_forall fun _ k _ _ p q => (g.narrow special k).gap p b q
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
  filter_upwards [g.outer_pos special r p,g.outer_pos special r q'] with h t u _ x _ k m
  have neg := u _ m
  rw [show dot2 (-n) x = -dot2 n x by simp [dot2];ring] at neg
  exact lt_asymm (t x k) (neg_lt_neg_iff.mp neg)

theorem exterior_clear [Finite T] :
    ∀ᶠ h : ℝ in 𝓝 0, (∀ w, Small (α w) h r) → L.Exterior special low (M h r) := by
  have a := eventually_all.mpr fun w => eventually_all.mpr fun s =>
    g.clear_block special r o simple mesh w s
  have b := eventually_all.mpr fun w => eventually_all.mpr fun d =>
    g.clear_pair special r o simple mesh w d
  filter_upwards [a,b] with h x y t
  exact ⟨fun w s => x w s t,fun w d => y w d t⟩

end Rising
end VertexDecision.Cap.Outline
