import VertexDecision.Darts

noncomputable section
namespace VertexDecision.Cap.Outline
open Relation
open scoped Classical

variable {V T P : Type} {r : T}
variable (L : Outline V T P) (G : Links T (Nonroot r)) (sel : Nonroot r → Fin 3)

def seats : Option P ⊕ Nonroot r ⊕ Nonroot r → Side T
  | .inl w => L.wall w
  | .inr (.inl e) => (sel e,e.val)
  | .inr (.inr e) => L.mate (sel e,e.val)

theorem seats_inj (h : L.Hits G sel) (tree : G.Tree) : Function.Injective (L.seats sel) := by
  have no_wall (w : Option P) (s : Side T) (hs : L.mate s ≠ s) : L.wall w ≠ s :=
    fun eq => hs ((L.fixed _).mpr ⟨w,eq⟩)
  have ne (i j : Nonroot r) : (sel i,i.val) ≠ L.mate (sel j,j.val) :=
    fun e => L.disjoint G sel h tree (.inl i) (.inl j) (congrArg hub e)
  rintro (w|i|i) (u|j|j) eq
  · exact congrArg Sum.inl (L.wall_injective eq)
  · exact (no_wall w _ (h j).2.1 eq).elim
  · exact (no_wall w _ (L.mate_free (h j).2.1) eq).elim
  · exact (no_wall u _ (h i).2.1 eq.symm).elim
  · exact congrArg (fun e => Sum.inr (Sum.inl e)) (Subtype.ext (congrArg Prod.snd eq))
  · exact (ne i j eq).elim
  · exact (no_wall u _ (L.mate_free (h i).2.1) eq.symm).elim
  · exact (ne j i eq.symm).elim
  · exact congrArg (fun e => Sum.inr (Sum.inr e))
      (Subtype.ext (congrArg Prod.snd (L.reverse.injective eq)))

def rotation (s t : Side T) := L.mate s ≠ s ∧ turn (L.mate s) = t

theorem same_base {s t : Side T} (e : L.rotation s t) : L.base s = L.base t := by
  rw [← e.2,L.mate_end e.1]

theorem same_origin {s t : Side T} (h : ReflTransGen L.rotation s t) : L.base s = L.base t := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (L.same_base e)

variable [Fintype T]

theorem closed_walk {s : Side T}
    (stay : ∀ u, ReflTransGen L.rotation s u → L.mate u ≠ u) :
    ReflTransGen (fun a b => L.rotation a b ∧ a ≠ s) (turn (L.mate s)) s := by
  let next (u : Side T) := turn (L.mate u)
  let avoid (a b : Side T) := L.rotation a b ∧ a ≠ s
  have init : L.rotation s (next s) := ⟨stay s .refl,rfl⟩
  have inject : Function.Injective next := turn_injective.comp L.reverse.injective
  by_contra no
  let Orbit := {u : Side T // ReflTransGen avoid (next s) u}
  have internal (u : Orbit) : L.mate u.val ≠ u.val := by
    refine stay _ (ReflTransGen.head init ?_)
    exact ReflTransGen.mono (fun _ _ h => h.1) _ _ u.property
  let f : Orbit → Orbit := fun u =>
    ⟨next u.val,u.property.tail ⟨⟨internal u,rfl⟩,fun e =>
      no ((congrArg (ReflTransGen avoid (next s)) e).mp u.property)⟩⟩
  have unique : Function.Injective f := by
    intro x y e
    exact Subtype.ext (inject (congrArg Subtype.val e))
  obtain ⟨u,hu⟩ := (Finite.surjective_of_injective unique) ⟨next s,.refl⟩
  have eq : u.val = s := inject (congrArg Subtype.val hu)
  exact no ((congrArg (ReflTransGen avoid (next s)) eq).mp u.property)

variable [Fintype P]

theorem seats_onto (count : Fintype.card T + 2 = Fintype.card (Option P))
    (h : L.Hits G sel) (tree : G.Tree) :
    Function.Surjective (L.seats sel) := by
  have eq : Fintype.card (Option P ⊕ Nonroot r ⊕ Nonroot r) = Fintype.card (Side T) := by
    simp only [Side,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have := card_nonroot r
    omega
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨L.seats_inj G sel h tree,eq⟩).2

theorem internal_pair (count : Fintype.card T + 2 = Fintype.card (Option P))
    (h : L.Hits G sel) (tree : G.Tree) {s : Side T} (free : L.mate s ≠ s) :
    ∃ e, (s = (sel e,e.val) ∧ s.2 = G.right e ∧ (L.mate s).2 = G.left e) ∨
      (s = L.mate (sel e,e.val) ∧ s.2 = G.left e ∧ (L.mate s).2 = G.right e) := by
  obtain ⟨w|e|e,rfl⟩ := L.seats_onto G sel count h tree s
  · exact (free (L.anchored w)).elim
  · exact ⟨e,.inl ⟨rfl,(h e).1.symm,(h e).2.2⟩⟩
  · refine ⟨e,.inr ⟨rfl,(h e).2.2,?_⟩⟩
    change (L.mate (L.mate (sel e,e.val))).2 = G.right e
    rw [L.reverse]
    exact (h e).1.symm

theorem rotate_to_boundary (count : Fintype.card T + 2 = Fintype.card (Option P))
    (s : Side T) : ∃ w, ReflTransGen L.rotation s (L.wall w) := by
  obtain ⟨F,k,tr,hit,_⟩ := L.generate (Classical.choice
    (show Nonempty P from by
      have pos : 0 < Fintype.card P := by rw [Fintype.card_option] at count; omega
      exact Fintype.card_pos_iff.mp pos)) count
  by_contra no
  have stay (u : Side T) (path : ReflTransGen L.rotation s u) : L.mate u ≠ u := by
    intro eq
    obtain ⟨w,rfl⟩ := (L.fixed _).mp eq
    exact no ⟨w,path⟩
  have free := stay s .refl
  obtain ⟨e,edges⟩ := L.internal_pair F k count hit tr free
  let R (a b : Side T) := L.rotation a b ∧ a ≠ s
  let start := turn (L.mate s)
  have path (u : Side T) (p : ReflTransGen R start u) :
      ReflTransGen (F.erase e).Adj start.2 u.2 := by
    induction p with
    | refl => exact .refl
    | @tail a b prev step ih =>
      have from_s : ReflTransGen L.rotation s a :=
        ReflTransGen.head ⟨free,rfl⟩ (ReflTransGen.mono (fun _ _ q => q.1) _ _ prev)
      have diff : a ≠ L.mate s := by
        intro eq
        have v := L.same_origin from_s
        rw [eq,L.ends _ free] at v
        exact L.low_distinct _ v
      obtain ⟨f,other⟩ := L.internal_pair F k count hit tr step.1.1
      have otherEdge : f ≠ e := by
        rintro rfl
        have hn := step.2
        rcases edges with ⟨h1,_⟩|⟨h1,_⟩ <;> rcases other with ⟨h2,_⟩|⟨h2,_⟩ <;>
          rw [h1,h2] at hn diff <;> first | exact hn rfl | exact diff rfl |
          exact diff (L.reverse _).symm
      refine ih.tail ⟨⟨f,otherEdge⟩,?_⟩
      change (F.left f = a.2 ∧ F.right f = b.2) ∨ (F.left f = b.2 ∧ F.right f = a.2)
      rw [← step.1.2]
      rcases other with ⟨_,l,r⟩ | ⟨_,l,r⟩
      · exact .inr ⟨r.symm,l.symm⟩
      · exact .inl ⟨l.symm,r.symm⟩
  have p : ReflTransGen (F.erase e).Adj (L.mate s).2 s.2 := path s (L.closed_walk stay)
  apply tr.2 e
  rcases edges with ⟨_,l,r⟩|⟨_,l,r⟩
  · rwa [l,r] at p
  · rw [l,r] at p
    exact (F.erase e).reverse p

end VertexDecision.Cap.Outline
