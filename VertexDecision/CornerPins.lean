import VertexDecision.Splice

noncomputable section
namespace VertexDecision.Cap
open Relation
open scoped Classical

theorem Links.tree_card {U K : Type} [Fintype U] [Fintype K]
    (G : Links U K) (root : U) (tree : G.Tree) :
    Fintype.card K + 1 = Fintype.card U := by
  obtain ⟨L,h,s⟩ := spanning G.Adj root (tree.1 root)
  choose k sk using show ∀ i, ∃ j,
    (G.left j = L.left i ∧ G.right j = L.right i) ∨
     (G.left j = L.right i ∧ G.right j = L.left i) from s
  have full : Function.Surjective k := by
    intro j
    by_contra m
    apply tree.2 j
    apply ReflTransGen.mono _ _ _ (h.1 _ _)
    rintro a b ⟨i,h⟩
    refine ⟨⟨k i,fun e => m ⟨i,e⟩⟩,?_⟩
    change (G.left (k i) = a ∧ G.right (k i) = b) ∨
      (G.left (k i) = b ∧ G.right (k i) = a)
    have := sk i
    grind
  have := Fintype.card_le_of_surjective _ full
  have := card_nonroot root
  have := G.bound tree.1
  omega

structure Pins (U K R : Type) where
  graph : Links U K
  tree : graph.Tree
  owner : R → U
  along : R ≃ R
  stays : ∀ x, owner (along x) = owner x
  long : ∀ x, along (along x) ≠ x
  cycle : ∀ x y, owner x = owner y → Cyclic along x y
  pin : K ⊕ K ↪ R
  first : ∀ k, owner (pin (.inl k)) = graph.left k
  second : ∀ k, owner (pin (.inr k)) = graph.right k
  root : R
  free : ∀ k, pin k ≠ root

namespace Pins
variable {U K R : Type} (A : Pins U K R)

def Keep (x : R) := ¬ ∃ i, A.pin (.inr i) = x

abbrev Bottom := {x : R // A.Keep x}

def left (k : K) : A.Bottom :=
  ⟨A.pin (.inl k),fun ⟨_,e⟩ => by cases A.pin.injective e⟩

def point (x : R) : A.Bottom :=
  if h : ∃ i, A.pin (.inr i) = x then A.left h.choose else ⟨x,h⟩

theorem keep_point (x : A.Bottom) : A.point x.val = x := by
  unfold point
  rw [dite_eq_right x.property]

theorem point_onto : Function.Surjective A.point := fun b => ⟨b.val,A.keep_point b⟩

theorem joint (k : K) : A.point (A.pin (.inl k)) = A.point (A.pin (.inr k)) := by
  have p : ∃ i, A.pin (.inr i) = A.pin (.inr k) := ⟨k,rfl⟩
  have eq := Sum.inr.inj (A.pin.injective p.choose_spec)
  rw [show A.point (A.pin (.inl k)) = A.left k from A.keep_point (A.left k)]
  rw [point,dite_eq_left p,eq]

theorem left_inj : Function.Injective (fun i => A.point (A.pin (.inl i))) := by
  intro a b e
  change A.point (A.left a).val = A.point (A.left b).val at e
  rw [A.keep_point,A.keep_point] at e
  exact Sum.inl.inj (A.pin.injective (congrArg Subtype.val e))

theorem pair (x y : R) (ne : x ≠ y) (h : A.point x = A.point y) :
    ∃ k, (x = A.pin (.inl k) ∧ y = A.pin (.inr k)) ∨
         (x = A.pin (.inr k) ∧ y = A.pin (.inl k)) := by
  have one (a b : R) (ka : A.Keep a) (g : A.point a = A.point b) (l : K)
      (eq : A.pin (.inr l) = b) : a = A.pin (.inl l) := by
    subst b
    rw [← A.joint,show A.point a = ⟨a,ka⟩ from A.keep_point ⟨a,ka⟩,
        show A.point (A.pin (.inl l)) = A.left l from A.keep_point (A.left l)] at g
    exact congrArg Subtype.val g
  by_cases ax : ∃ i, A.pin (.inr i) = x
  · obtain ⟨k,rfl⟩ := ax
    by_cases ay : ∃ i, A.pin (.inr i) = y
    · obtain ⟨l,rfl⟩ := ay
      rw [← A.joint,← A.joint] at h
      obtain rfl := A.left_inj h
      contradiction
    · exact ⟨k,.inr ⟨rfl,one _ _ ay h.symm k rfl⟩⟩
  · by_cases ay : ∃ i, A.pin (.inr i) = y
    · obtain ⟨l,rfl⟩ := ay
      exact ⟨l,.inl ⟨one _ _ ax h l rfl,rfl⟩⟩
    · rw [show A.point x = ⟨x,ax⟩ from A.keep_point ⟨x,ax⟩,
          show A.point y = ⟨y,ay⟩ from A.keep_point ⟨y,ay⟩] at h
      exact (ne (congrArg Subtype.val h)).elim

def plates : Plates U K A.Bottom R where
  graph := A.graph
  tree := A.tree
  owner := A.owner
  along := A.along
  stays := A.stays
  long := A.long
  cycle := A.cycle
  point := A.point
  left k := A.pin (.inl k)
  right k := A.pin (.inr k)
  first := A.first
  second := A.second
  joint := A.joint
  distinct := A.left_inj
  meeting x y neq := A.pair _ _ (fun e => neq (congrArg _ e))
  root := A.root
  free x h := by
    by_contra m
    obtain ⟨k,⟨_,e⟩|⟨_,e⟩⟩ := A.pair _ _ m h <;> exact A.free _ e.symm
  unique x y same h := by
    by_contra m
    obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := A.pair _ _ m h <;>
      rw [A.first,A.second] at same <;> apply A.tree.2 k <;> rw [same]

def restore : A.Bottom ⊕ K → R := Sum.elim Subtype.val (fun i => A.pin (.inr i))

def split : A.Bottom ⊕ K ≃ R := Equiv.ofBijective A.restore (by
  constructor
  · rintro (x|x) (y|y) h
    · exact congrArg _ (Subtype.ext h)
    · exact (x.property ⟨y,h.symm⟩).elim
    · exact (y.property ⟨x,h⟩).elim
    · exact congrArg _ (Sum.inr.inj (A.pin.injective h))
  · intro x
    by_cases k : ∃ i, A.pin (.inr i) = x
    · obtain ⟨i,rfl⟩ := k
      exact ⟨.inr i,rfl⟩
    · exact ⟨.inl ⟨x,k⟩,rfl⟩)

theorem bottom_count [Fintype R] [Fintype K] [Fintype U] :
    Fintype.card A.Bottom + Fintype.card U = Fintype.card R + 1 := by
  have eq := Fintype.card_congr A.split
  rw [Fintype.card_sum] at eq
  have := A.graph.tree_card (A.owner A.root) A.tree
  omega

end Pins
end VertexDecision.Cap
