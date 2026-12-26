import VertexDecision.UniversalDecorWelds

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Cap Relation
open Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {F G : Type} {D : Board F} {m n : ℕ} {u : ℤ} {h : 0 < u}
    {Q : Fin n → Equation (Fin m)} {d : ℕ}

abbrev Weld (D : Board F) := Fin D.welds.length
abbrev Key (D : Board F) := Fin D.pins.length
abbrev Sound (D : Board F) := Aligned D.pins D.welds

theorem key_unique (t : D.graph.Tree) {a b : Key D}
    (e : pair (D.pins.get a) = pair (D.pins.get b) ∨
      pair (D.pins.get a) = (pair (D.pins.get b)).swap) : a = b := by
  by_contra ne
  apply t.2 b
  apply ReflTransGen.single
  refine ⟨⟨a,ne⟩,?_⟩
  exact e.imp (fun k => ⟨congrArg Prod.fst k,congrArg Prod.snd k⟩)
    (fun k => ⟨congrArg Prod.fst k,congrArg Prod.snd k⟩)

theorem key_ne (t : D.graph.Tree) (a : Key D) :
    (D.pins.get a).src ≠ (D.pins.get a).dst := by
  intro eq
  apply t.2 a
  change ReflTransGen _ (D.pins.get a).src (D.pins.get a).dst
  rw [eq]

theorem keys_nodup (t : D.graph.Tree) : (D.pins.map pair).Nodup := by
  rw [List.Nodup,List.pairwise_map,List.pairwise_iff_get]
  intro a b e eq
  exact (ne_of_lt e) (key_unique t (.inl eq))

theorem welds_nodup (a : Sound D) (t : D.graph.Tree) : D.welds.Nodup :=
  (keys_nodup t).sublist a.order

theorem certified (a : Sound D) (w : Weld D) :
    ∃ i : Key D, pair (D.pins.get i) = D.welds.get w ∧
      (D.pins.get i).left = (D.pins.get i).right := by
  obtain ⟨p,e,l,r⟩ := a.pin _ (List.get_mem _ w)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp e
  exact ⟨i,l,r⟩

def key (a : Sound D) (w : Weld D) : Key D := (certified a w).choose
def anchor (a : Sound D) (w : Weld D) := (D.pins.get (key a w)).left

theorem at_weld (a : Sound D) (w : Weld D) :
    D.pins.get (key a w) = ⟨(D.welds.get w).1,(D.welds.get w).2,anchor a w,anchor a w⟩ := by
  obtain ⟨p,q⟩ := (certified a w).choose_spec
  change pair (D.pins.get (key a w)) = _ at p
  change (D.pins.get (key a w)).left = (D.pins.get (key a w)).right at q
  rw [← p,anchor]
  generalize D.pins.get (key a w) = v at q ⊢
  obtain ⟨s,t,x,y⟩ := v
  change x = y at q
  subst y
  rfl

theorem key_match (a : Sound D) (w : Weld D) :
    pair (D.pins.get (key a w)) = D.welds.get w := (certified a w).choose_spec.1

theorem key_injective (a : Sound D) (t : D.graph.Tree) : Function.Injective (key a) := by
  intro i j e
  apply (welds_nodup a t).get_inj_iff.mp
  rw [← key_match a i,← key_match a j,e]

def matchKey (a : Sound D) (t : D.graph.Tree) : Weld D ↪ Key D := ⟨key a,key_injective a t⟩

theorem order_unique (a : Sound D) (t : D.graph.Tree) (w : Weld D) (i : Key D) :
    (pair (D.pins.get i) = D.welds.get w ∨
      pair (D.pins.get i) = (D.welds.get w).swap) ↔ i = key a w := by
  rw [← key_match a w]
  exact ⟨key_unique t,fun e => .inl (congrArg (fun k => pair (D.pins.get k)) e)⟩

theorem weld_ne (a : Sound D) (t : D.graph.Tree) (w : Weld D) :
    (D.welds.get w).1 ≠ (D.welds.get w).2 := by
  rw [← key_match a w]
  exact key_ne t (key a w)

theorem no_reverse (a : Sound D) (t : D.graph.Tree) (w z : Weld D) :
    D.welds.get w ≠ (D.welds.get z).swap := by
  intro eq
  have k := (order_unique a t z (key a w)).mp (.inr ((key_match a w).trans eq))
  obtain rfl := key_injective a t k
  exact weld_ne a t w (congrArg Prod.fst eq)

theorem assigned (a : Sound D) (t : D.graph.Tree) (w : Weld D) :
    ∃! i : Key D, pair (D.pins.get i) = D.welds.get w ∧
      (D.pins.get i).left = (D.pins.get i).right :=
  ⟨key a w,(certified a w).choose_spec,fun i e => (order_unique a t w i).mp (.inl e.1)⟩

end VertexDecision.Universal.Decor
