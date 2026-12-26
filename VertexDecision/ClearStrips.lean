import VertexDecision.TwinStrict
import VertexDecision.OuterLimit

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Plane WallLine Slice Filter _root_.Topology
open scoped Classical

variable {V T P I : Type} (L : Outline V T P) (special : P)
    (low : V → V2) (mouth : Bool → P → Bool → V2)

abbrev StripPoint (V P : Type) := V ⊕ Bool × P × Bool

def stripXY : StripPoint V P → V2
  | .inl i => low i
  | .inr (b,p,k) => mouth b p k

def stripRegion (w : Option P) : Set (StripPoint V P) :=
  {x | match x with
    | .inl i => i ∈ L.pairAt (L.wall w)
    | .inr (b,p,_) => host special b p = w}

def blockRegion (P : Type) (s : Side T) : Set (StripPoint V P) :=
  {x | match x with
    | .inl i => i ∈ L.block s
    | .inr _ => False}

structure ClearStrips : Prop where
  blocks : ∀ (w : Option P) (j : Side T), (∀ i ∈ L.pairAt (L.wall w), i ∉ L.block j) →
    Strict (stripXY low mouth) (L.stripRegion special w) (L.blockRegion P j)
  sides : ∀ w d, (∀ i ∈ L.pairAt (L.wall w), i ∉ L.pairAt (L.wall d)) →
    Strict (stripXY low mouth) (L.stripRegion special w) (L.stripRegion special d)

variable {L special low mouth} {F : Filter I} {X : I → V → V2}
    {M : I → Bool → P → Bool → V2}

theorem ClearStrips.twin [Finite V] [Finite P] {Y : V → V2} {Z : Bool → P → Bool → V2}
    {s : Seeds} {n N : ℕ} (g : L.ClearStrips special low mouth)
    (u : ∀ i, Twin2 s n (low i) (Y i)) (m : ∀ b p i, Twin2 s n (mouth b p i) (Z b p i))
    (h : Agrees s N) (e : 1000*(n+1) ≤ N) : L.ClearStrips special Y Z := by
  have both (x : StripPoint V P) : Twin2 s n (stripXY low mouth x) (stripXY Y Z x) := by
    rcases x with i|⟨b,p,i⟩
    · exact u i
    exact m b p i
  exact ⟨fun w j t => (g.blocks w j t).twin both h e,fun w d t => (g.sides w d t).twin both h e⟩

theorem Approaches.strips [Finite V] [Finite P] [Finite T]
    (g : L.Approaches special low F X M) (o : L.Oriented low) (simple : L.Simple)
    (mesh : L.LowMesh low) : ∀ᶠ i in F, L.ClearStrips special (X i) (M i) := by
  let B (b : Bool) (p : P) (_ : Bool) := if b then low (L.endAt (host special b p))
    else low (L.startAt (host special b p))
  have cont (x : StripPoint V P) :
      Tendsto (fun i => stripXY (X i) (M i) x) F (𝓝 (stripXY low B x)) := by
    rcases x with i|⟨b,p,k⟩
    · exact g.base i
    exact g.slot b p k
  have initial (w : Option P) (x) (e : x ∈ L.stripRegion special w) :
      ∃ i ∈ L.pairAt (L.wall w), low i = stripXY low B x := by
    rcases x with i|⟨b,p,k⟩
    · exact ⟨i,e,rfl⟩
    change host special b p = w at e
    subst w
    cases b
    · exact ⟨_,Set.mem_insert _ _,rfl⟩
    exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_singleton _),rfl⟩
  have blocks : ∀ᶠ i in F, ∀ w j, (∀ x ∈ L.pairAt (L.wall w), x ∉ L.block j) →
      Strict (stripXY (X i) (M i)) (L.stripRegion special w) (L.blockRegion P j) := by
    refine eventually_all.mpr fun w => open_finite fun j e => ?_
    obtain ⟨n,c,p,q⟩ := pair_block o simple mesh e
    apply Strict.keep _ cont
    refine ⟨n,c,?_,?_⟩
    · intro x a
      obtain ⟨i,t,y⟩ := initial w x a
      rw [← y]
      exact p i t
    rintro (i|i) k
    · exact q i k
    exact False.elim k
  have sides : ∀ᶠ i in F, ∀ w d, (∀ x ∈ L.pairAt (L.wall w), x ∉ L.pairAt (L.wall d)) →
      Strict (stripXY (X i) (M i)) (L.stripRegion special w) (L.stripRegion special d) := by
    refine eventually_all.mpr fun w => open_finite fun d e => ?_
    obtain ⟨n,c,p,q⟩ := pair_apart o simple mesh e
    apply Strict.keep _ cont
    refine ⟨n,c,?_,?_⟩
    · intro x a
      obtain ⟨i,t,y⟩ := initial w x a
      rw [← y]
      exact p i t
    intro x a
    obtain ⟨i,t,y⟩ := initial d x a
    rw [← y]
    exact q i t
  filter_upwards [blocks,sides] with i a b
  exact ⟨a,b⟩

theorem stripAbove {n : V2} {c : ℝ} {x : V2} {w : Option P}
    (p : ∀ i ∈ L.stripRegion special w, c < dot2 n (stripXY low mouth i))
    (e : L.beyondSide special low mouth w x) : c < dot2 n x := by
  have a := p (.inl (L.startAt w)) (Set.mem_insert _ _)
  have b := p (.inl (L.endAt w)) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine Outside.test e n c a.le b.le (.inl a) ?_
  rintro _ ⟨u,q,i,t,rfl⟩
  exact p (.inr (u,q,i)) t

theorem ClearStrips.exterior [Fintype P] [Finite T] (g : L.ClearStrips special low mouth)
    (o : L.Oriented low) (simple : L.Simple) (mesh : L.LowMesh low)
    (spread : L.Spread special low mouth) : L.Exterior special low mouth := by
  constructor
  · intro w j x u t
    by_cases left : L.startAt w ∈ L.block j
    · exact spread.avoid_start mesh o simple u t left
    by_cases right : L.endAt w ∈ L.block j
    · exact spread.avoid_end mesh o simple u t right
    have dis : ∀ i ∈ L.pairAt (L.wall w), i ∉ L.block j := by
      intro i e
      rcases Set.mem_insert_iff.mp e with rfl|e
      · exact left
      rw [Set.mem_singleton_iff.mp e]
      exact right
    obtain ⟨n,c,p,q⟩ := g.blocks w j dis
    exact lt_asymm (stripAbove p u) (low_strict (fun i a => q (.inl i) a) t)
  intro w d x e p q
  by_cases a : L.succ w = d
  · exact spread.gap q a p
  by_cases b : L.succ d = w
  · exact spread.gap p b q
  have dis : ∀ i ∈ L.pairAt (L.wall w), i ∉ L.pairAt (L.wall d) := by
    intro i
    simp only [pairAt,Set.mem_insert_iff,Set.mem_singleton_iff,L.follow]
    rintro (k|k) (m|m) <;> have t := L.unique (k.symm.trans m)
    · exact e t
    · exact b t.symm
    · exact a t
    · exact e (L.perm.injective t)
  obtain ⟨n,c,l,r⟩ := g.sides w d dis
  have neg : ∀ i ∈ L.stripRegion special d, -c < dot2 (-n) (stripXY low mouth i) := by
    intro i a
    rw [show dot2 (-n) (stripXY low mouth i) = -dot2 n (stripXY low mouth i) by simp [dot2];ring]
    exact neg_lt_neg (r _ a)
  have k := stripAbove neg q
  rw [show dot2 (-n) x = -dot2 n x by simp [dot2];ring] at k
  exact lt_asymm (stripAbove l p) (neg_lt_neg_iff.mp k)

end VertexDecision.Cap.Outline
