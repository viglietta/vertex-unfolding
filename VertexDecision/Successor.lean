import VertexDecision.Perimeter

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare Relation
open scoped Classical

abbrev Corner (xs : List V2) := {x // x ∈ corners xs}

instance cornerType (xs : List V2) : Fintype (Corner xs) :=
  Fintype.ofFinset xs.toFinset (by intro x; simp [corners])

theorem corner_bound (xs : List V2) : Fintype.card (Corner xs) ≤ xs.length := by
  have e := Fintype.card_ofFinset (p := corners xs) xs.toFinset
    (by intro x; simp [corners])
  exact le_trans e.le (List.toFinset_card_le xs)

namespace Perimeter
variable {xs : List V2} (h : Perimeter xs) {p q : V2}

def next (x : Corner xs) : Corner xs :=
  ⟨(h.next_exists x.property).choose,(h.next_exists x.property).choose_spec.2.1⟩

theorem goes (x : Corner xs) : edge xs x.val (h.next x).val :=
  (h.next_exists x.property).choose_spec

theorem follows (x y : Corner xs) (e : StrictSide (corners xs) x.val y.val) :
    h.next x = y := Subtype.ext (unique h.rich (h.goes x).2.2 e (h.next x).property y.property)

theorem onto : Function.Surjective h.next := by
  intro y
  obtain ⟨x,u,_,t⟩ := h.prior_exists y.property
  exact ⟨⟨x,u⟩,h.follows _ _ t⟩

def around : Corner xs ≃ Corner xs :=
  Equiv.ofBijective h.next (Finite.surjective_iff_bijective.mp h.onto)

theorem no_turn (x : Corner xs) : h.around (h.around x) ≠ x := by
  let y := h.around x
  intro e
  have ab := (h.goes x).2.2
  have ba : StrictSide (corners xs) y.val (h.around y).val := (h.goes y).2.2
  change h.around y = x at e
  rw [e] at ba
  obtain ⟨z,hz,u,v⟩ := h.rich x.val y.val
  have a : 0 < Cell.turn x.val y.val z := ((ab z hz).resolve_left u).resolve_left v
  have b : 0 < Cell.turn y.val x.val z := ((ba z hz).resolve_left v).resolve_left u
  simp [Cell.turn,Plane.det] at a b
  linarith

theorem cycle (a b : Corner xs) : Cap.Cyclic h.around a b := by
  have path := h.walks a.property b.property
  suffices f : ∀ z, ReflTransGen (edge xs) a.val z →
      ∀ x : Corner xs, x.val = z → Cap.Cyclic h.around a x from f b.val path b rfl
  intro z k
  induction k with
  | refl =>
    intro x e
    rw [Subtype.ext e]
  | @tail u v _ r ih =>
    intro y e
    let x : Corner xs := ⟨u,r.1⟩
    exact (ih x rfl).tail (show h.around x = y from
      h.follows x y (by rw [e]; exact r.2.2))

theorem law {W : V2 → V2 → Prop} (v : xs.head? = some p)
    (g : Trail W xs p) (a : Corner xs) : W a.val (h.around a).val := by
  have exists_edge : ∃ y ∈ corners xs, StrictSide (corners xs) a.val y ∧ W a.val y := by
    obtain ⟨z,r,d,_⟩ := h.rich a.val a.val
    obtain ⟨b,t,k⟩ := h.circuit
    obtain rfl := Option.some.inj (t.symm.trans v)
    cases xs with
    | nil => simp at t
    | cons u l =>
      have eq : u = b := by simpa using t
      subst u
      have m : b ∈ corners (b::l) := List.mem_cons_self ..
      let D := fun x y => StrictSide (corners (b::l)) x y ∧ W x y
      have s : Along D b (l ++ [b]) := Along.together k g
      have pth := s.walks m m (fun _ e => List.mem_cons_of_mem _ e)
      rcases ((pth _ a.property).2.trans (pth _ r).1).cases_head with e|⟨y,f,_⟩
      · exact (d e.symm).elim
      · exact ⟨y,f.2⟩
  obtain ⟨y,r,k,l⟩ := exists_edge
  have t : h.around a = (⟨y,r⟩ : Corner xs) := h.follows _ _ k
  rw [t]
  exact l

end Perimeter
end VertexDecision.Lock.Plate
