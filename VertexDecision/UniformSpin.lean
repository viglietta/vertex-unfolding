import VertexDecision.TiltCost

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Filter Tilt _root_.Topology
open scoped Classical

namespace Catalog

variable {U K R : Type} {A : Pins U K R} {C : R → P2} {w : U → ℝ} {P : A.Ancestry}
    (X : Finset P2) (W : Finset ℝ)

structure GoodSpin (q : ℚ) : Prop where
  generic : ∀ x ∈ X, ∀ y ∈ X, real2 x ≠ real2 y →
    (real2 (spin q x)).1 ≠ (real2 (spin q y)).1
  order : ∀ x ∈ X, ∀ y ∈ X, (real2 x).1 < (real2 y).1 →
    (real2 (spin q x)).1 < (real2 (spin q y)).1
  narrow : ∀ x ∈ X, ∀ y ∈ X, ∀ b ∈ W, |(real2 x).1-(real2 y).1| < b →
    |(real2 (spin q x)).1-(real2 (spin q y)).1| < b

theorem spin_exists : ∃ q : ℚ, GoodSpin X W q := by
  let f (i : X) (s : ℝ) := (spin s (real2 i.val)).1
  let test (_ : Unit) (s : ℝ) := ∀ i j : X,
    (real2 i.val ≠ real2 j.val → 0 < s → f i s ≠ f j s) ∧
    ((real2 i.val).1 < (real2 j.val).1 → f i s < f j s) ∧
    ∀ b : W, |(real2 i.val).1-(real2 j.val).1| < b.val → |f i s-f j s| < b.val
  have k : ∀ u, ∀ᶠ s in 𝓝 (0:ℝ), test u s := by
    intro _
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have d : Continuous (fun s => f i s - f j s) :=
      (spin_cont _).fst.sub (spin_cont _).fst
    apply Eventually.and
    · by_cases e : real2 i.val ≠ real2 j.val
      · exact (spin_general e).mono fun _ g _ => g
      · exact Eventually.of_forall fun _ h => (e h).elim
    apply Eventually.and
    · by_cases e : (real2 i.val).1 < (real2 j.val).1
      · have z : f i 0 - f j 0 < 0 := sub_neg.mpr (by simpa [f] using e)
        exact (d.continuousAt.eventually (gt_mem_nhds z)).mono fun _ g _ => sub_neg.mp g
      · exact Eventually.of_forall fun _ h => (e h).elim
    apply eventually_all.mpr
    intro b
    by_cases e : |(real2 i.val).1-(real2 j.val).1| < b.val
    · have z : |f i 0 - f j 0| < b.val := by simpa [f] using e
      exact (d.abs.continuousAt.eventually (gt_mem_nhds z)).mono fun _ g _ => g
    · exact Eventually.of_forall fun _ h => (e h).elim
  obtain ⟨q,pos,t⟩ := Cell.rational_threshold test k
  have g : (0:ℝ) < q := by exact_mod_cast pos
  have e := t q g.le le_rfl ()
  refine ⟨q,?_,?_,?_⟩
  · intro x hx y hy a
    simpa [f] using (e ⟨x,hx⟩ ⟨y,hy⟩).1 a g
  · intro x hx y hy a
    simpa [f] using (e ⟨x,hx⟩ ⟨y,hy⟩).2.1 a
  · intro x hx y hy b hb a
    simpa [f] using (e ⟨x,hx⟩ ⟨y,hy⟩).2.2 ⟨b,hb⟩ a

theorem rotate {q : ℚ} (g : GoodSpin X W q) (t : Prototype P C w)
    (a : ∀ i, C i ∈ X) (b : ∀ u, w u ∈ W) :
    Prototype P (spun C q) w ∧ A.DistinctX (real2 ∘ spun C q) := by
  refine ⟨⟨?_,?_,fun u => ⟨(t.width u).1,A.spin_width C w q u (t.width u).2⟩,?_⟩,?_⟩
  · intro i j e l r
    simpa only [Function.comp_apply,spun,spin_cast,spin_turn] using t.faces i j e l r
  · intro u e i p z
    exact g.order _ (a _) _ (a _) (t.incoming u e i p z)
  · intro i u e
    exact g.narrow _ (a _) _ (a _) _ (b u) (t.span i u e)
  · intro i j e l
    exact g.generic _ (a _) _ (a _) (t.faces.injective i j e l)

def Exposed (p : P2) (S : Finset P2) (n : V2) :=
  n.2 ≠ 0 ∧ ∀ x ∈ S, dot2 n (real2 x-real2 p) < 0

def normal (p : P2) (S : Finset P2) :=
  if h : ∃ n, Exposed p S n then h.choose else (0 : V2)

def Limits (B : ℚ) := 1 < B ∧
  (∀ p ∈ X, ∀ S ⊆ X, |-(normal p S).1/(normal p S).2| < (B:ℝ)) ∧
  ∀ x ∈ X, ∀ y ∈ X, |slope (real2 x-real2 y)| < (B:ℝ)

theorem limited : ∃ B, Limits X B := by
  let cost (i : X × ↥X.powerset) : ℝ :=
    |-(normal i.1.val i.2.val).1/(normal i.1.val i.2.val).2|
  let chord (i : X × X) := |slope (real2 i.1.val-real2 i.2.val)|
  obtain ⟨u,a⟩ := Set.finite_range cost |>.bddAbove
  obtain ⟨v,b⟩ := Set.finite_range chord |>.bddAbove
  obtain ⟨m,h⟩ := exists_nat_gt (max 1 (max u v))
  obtain ⟨d,e⟩ := max_lt_iff.mp h
  obtain ⟨f,g⟩ := max_lt_iff.mp e
  refine ⟨m,by exact_mod_cast d,?_,?_⟩
  · intro p hp S hS
    let i : X × ↥X.powerset := (⟨p,hp⟩,⟨S,Finset.mem_powerset.mpr hS⟩)
    rw [Rat.cast_natCast]
    exact (a (Set.mem_range_self i)).trans_lt f
  · intro p hp q hq
    let i : X × X := (⟨p,hp⟩,⟨q,hq⟩)
    rw [Rat.cast_natCast]
    exact (b (Set.mem_range_self i)).trans_lt g

theorem provide {B : ℚ} (lim : Limits X B) (a : ∀ i, C i ∈ X)
    (h : A.ConvexRows (real2 ∘ C)) (g : A.DistinctX (real2 ∘ C)) :
    ∃ N, A.Supports (real2 ∘ C) N B := by
  let S (p : R) := X.filter fun y => ∃ j, A.owner j = A.owner p ∧ j ≠ p ∧ C j = y
  let N (p : R) := normal (C p) (S p)
  have ok (p : R) : Exposed (C p) (S p) (N p) := by
    obtain ⟨n,k,e⟩ := A.exposed_corner (real2 ∘ C) h g p
    have good : ∃ n, Exposed (C p) (S p) n := by
      refine ⟨n,k,?_⟩
      intro y hy
      obtain ⟨j,u,d,rfl⟩ := (Finset.mem_filter.mp hy).2
      exact e j u d
    unfold N normal
    rw [dite_eq_left good]
    exact good.choose_spec
  refine ⟨N,lim.1,fun i => (ok i).1,fun i => lim.2.1 _ (a i) (S i) (Finset.filter_subset ..),
    fun i j => lim.2.2 _ (a i) _ (a j),?_⟩
  exact fun p x u e => (ok p).2 (C x) (Finset.mem_filter.mpr ⟨a x,x,u,e,rfl⟩)

end Catalog
end VertexDecision.Cap.Pins
