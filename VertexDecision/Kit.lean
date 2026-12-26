import VertexDecision.Successor
import VertexDecision.TreeSpace
import VertexDecision.PlaneTest

noncomputable section
namespace VertexDecision
open Flare Lock.Plate Cap
open scoped Classical

def Cap.Links.endAt {U K : Type} (G : Links U K) : K ⊕ K → U := Sum.elim G.left G.right

structure Kit (U K : Type) where
  graph : Links U K
  tree : graph.Tree
  list : U → List V2
  ring : ∀ u, Perimeter (list u)
  joint : K ⊕ K → V2
  mem : ∀ k, joint k ∈ Lock.Plate.corners (list (graph.endAt k))
  once : ∀ i j, graph.endAt i = graph.endAt j → joint i = joint j → i = j
  scale : U → ℝ

namespace Kit
variable {U K : Type} (A : Kit U K)

abbrev Flag := Σ u : U, Lock.Plate.Corner (A.list u)

def turn : A.Flag ≃ A.Flag :=
  Equiv.sigmaCongrRight fun u => (A.ring u).around

def pin : K ⊕ K ↪ A.Flag where
  toFun i := ⟨A.graph.endAt i,A.joint i,A.mem i⟩
  inj' := by
    intro i j e
    exact A.once i j (congrArg Sigma.fst e) (congrArg (fun x : A.Flag => x.2.val) e)

theorem circuit (x y : A.Flag) (e : x.1 = y.1) : Cyclic A.turn x y := by
  obtain ⟨u,p⟩ := x
  obtain ⟨v,q⟩ := y
  change u = v at e
  subst v
  induction (A.ring u).cycle p q with
  | refl => exact .refl
  | tail _ step ih =>
    cases step
    exact ih.tail rfl

def Placed (f : U → V2 → V2) :=
  (∀ u, ∀ x ∈ Lock.Plate.corners (A.list u), ∀ y ∈ Lock.Plate.corners (A.list u),
    sq2 (f u x - f u y) = A.scale u * sq2 (x-y)) ∧
  (∀ u v, u ≠ v → Apart (f u '' Lock.Plate.corners (A.list u)) (f v '' Lock.Plate.corners (A.list v))) ∧
  (∀ k, f (A.graph.left k) (A.joint (.inl k)) = f (A.graph.right k) (A.joint (.inr k)))

theorem two (u : U) : 2 ≤ Fintype.card (Lock.Plate.Corner (A.list u)) := by
  have g := (A.ring u).rich
  obtain ⟨x,hx,_⟩ := g 0 0
  obtain ⟨y,hy,e,_⟩ := g x x
  have k : Nontrivial (Lock.Plate.Corner (A.list u)) :=
    ⟨⟨⟨y,hy⟩,⟨x,hx⟩,fun eq => e (congrArg Subtype.val eq)⟩⟩
  exact Fintype.one_lt_card

variable [Fintype U] [Fintype K] [Nonempty U]

theorem loose : ∃ x, ∀ i, A.pin i ≠ x := by
  obtain ⟨r⟩ := ‹Nonempty U›
  have c := A.graph.tree_card r A.tree
  have g : ∑ _ : U, 2 ≤ Fintype.card A.Flag := by
    rw [Fintype.card_sigma]
    exact Finset.sum_le_sum (fun u _ => A.two u)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at g
  by_contra! d
  have k := Fintype.card_le_of_surjective A.pin d
  rw [Fintype.card_sum] at k
  omega

def pins : Pins U K A.Flag where
  graph := A.graph
  tree := A.tree
  owner := Sigma.fst
  along := A.turn
  stays := fun _ => rfl
  long := by
    rintro ⟨u,x⟩ h
    apply (A.ring u).no_turn x
    exact eq_of_heq (Sigma.mk.inj h).2
  cycle := A.circuit
  pin := A.pin
  first := fun _ => rfl
  second := fun _ => rfl
  root := A.loose.choose
  free := A.loose.choose_spec

def Scaled (c : A.Flag → V2) := ∀ (u : U) (x y : Lock.Plate.Corner (A.list u)),
  sq2 (c ⟨u,x⟩ - c ⟨u,y⟩) = A.scale u * sq2 (x.val-y.val)

theorem mark {g : A.Flag → V2} {f : U → V2 → V2}
    (h : ∀ (u : U) (x : Lock.Plate.Corner (A.list u)), f u x.val = g ⟨u,x⟩)
    (u : U) :
    A.pins.printFace g u = convexHull ℝ (f u '' Lock.Plate.corners (A.list u)) := by
  unfold Pins.printFace
  congr 1
  ext p
  constructor
  · rintro ⟨⟨v,x⟩,e,rfl⟩
    change v = u at e
    subst v
    exact ⟨_,x.property,h _ x⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨u,x,hx⟩,rfl,(h _ ⟨x,hx⟩).symm⟩

theorem print_iff {c : A.Flag → V2} (s : A.Scaled c) :
    A.pins.Paper c ↔ ∃ f, A.Placed f := by
  constructor
  · rintro ⟨g,r⟩
    let f (u : U) (x : V2) := if h : x ∈ Lock.Plate.corners (A.list u) then g ⟨u,x,h⟩ else (0:V2)
    have e (u : U) (x : Lock.Plate.Corner (A.list u)) : f u x.val = g ⟨u,x⟩ := by
      unfold f
      rw [dite_eq_left x.property]
    refine ⟨f,?_,?_,?_⟩
    · intro u x hx y hy
      rw [show f u x = _ from e u ⟨x,hx⟩,show f u y = _ from e u ⟨y,hy⟩,
        r.rigid ⟨u,x,hx⟩ ⟨u,y,hy⟩ rfl,s]
    · intro u v ne
      rw [← separation_iff,← A.mark e,← A.mark e]
      exact r.apart u v ne
    · intro k
      exact (e _ ⟨_,A.mem (.inl k)⟩).trans
        ((r.pin k).trans (e _ ⟨_,A.mem (.inr k)⟩).symm)
  · rintro ⟨f,m,a,j⟩
    let g : A.Flag → V2 := fun x => f x.1 x.2.val
    refine ⟨g,?_,?_,j⟩
    · rintro ⟨u,x⟩ ⟨v,y⟩ e
      change u = v at e
      subst v
      exact (m u _ x.property _ y.property).trans (s u x y).symm
    · intro u v ne
      have eq := A.mark (g := g) (f := f) (fun _ _ => rfl)
      rw [eq,eq]
      exact (separation_iff _ _).mpr (a u v ne)

end Kit
end VertexDecision
