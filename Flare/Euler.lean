import Flare.Pattern
import Flare.Resilience

noncomputable section

namespace Flare.Stack

open Sections

variable {n : ℕ} (o : Order n)

private abbrev LocalDart := {p : Corner × Corner // darts p.1 p.2 ∨ darts p.2 p.1}

set_option maxHeartbeats 800000 in
private theorem dart_count : Fintype.card LocalDart = 24 := by decide

private abbrev Dart (o : Order n) := {p : Slot n × Slot n // Adjoins o p.1 p.2}

private theorem within {v : Vertex n} {a b : Corner} (h : Adjoins o (v,a) (v,b)) :
    darts a b ∨ darts b a := by
  rcases h with h | h
  · exact h.2
  · exact (neighbor_ne v _ h.2.2.1).elim

private theorem outside {v w : Vertex n} {a b : Corner} (ne : v ≠ w)
    (h : Adjoins o (v,a) (w,b)) :
    rim a ∧ rim b ∧ neighbor v (o v (index a)) = w ∧ neighbor w (o w (index b)) = v :=
  h.resolve_left (fun t => ne t.1)

private def encode (p : Dart o) : Vertex n × (LocalDart ⊕ Fin 3) :=
  (p.val.1.1, if e : p.val.1.1 = p.val.2.1 then
     .inl ⟨(p.val.1.2,p.val.2.2), by
       refine within o (v := p.val.2.1) ?_
       have h : Adjoins o (p.val.1.1,p.val.1.2) p.val.2 := p.property
       rw [e] at h
       exact h⟩
   else .inr (index p.val.1.2))

private theorem encode_injective : Function.Injective (encode o) := by
  rintro ⟨⟨⟨v,a⟩,⟨w,b⟩⟩,h⟩ ⟨⟨⟨x,u⟩,⟨y,z⟩⟩,k⟩ he
  have eq : v = x := congrArg Prod.fst he
  subst x
  apply Subtype.ext
  by_cases vw : v = w
  · subst w
    by_cases vy : v = y
    · subst y
      simp [encode] at he
      simp [he]
    · simp [encode,vy] at he
  by_cases vy : v = y
  · subst y
    simp [encode,vw] at he
  simp [encode,vw,vy] at he
  obtain ⟨ha,hb,ew,ev⟩ := outside o vw h
  obtain ⟨hu,hz,ey,ex⟩ := outside o vy k
  have au : a = u := (tip_index a ha).symm.trans ((congrArg tip he).trans (tip_index u hu))
  subst u
  have wy : w = y := ew.symm.trans ey
  subst wy
  have bz := (o w).injective (neighbor_injective w (ev.trans ex.symm))
  exact Prod.ext rfl (Prod.ext rfl ((tip_index b hb).symm.trans
    ((congrArg tip bz).trans (tip_index z hz))))

private theorem encode_surjective : Function.Surjective (encode o) := by
  rintro ⟨v,⟨⟨a,b⟩,h⟩|i⟩
  · exact ⟨⟨((v,a),(v,b)),Or.inl ⟨rfl,h⟩⟩, by simp [encode]⟩
  let w := neighbor v (o v i)
  have ne : v ≠ w := (neighbor_ne _ _).symm
  obtain ⟨j,hj⟩ := neighbor_rev (v := v) (w := w) ⟨_,rfl⟩
  let k := (o w).symm j
  have h : Adjoins o (v,tip i) (w,tip k) := by
    refine Or.inr ⟨rim_tip _,rim_tip _,?_,?_⟩
    · simp [w]
    · simp [k,hj]
  exact ⟨⟨((v,tip i),(w,tip k)),h⟩,by simp [encode,ne]⟩

open scoped Classical

theorem directed_edges :
    Fintype.card {p : Slot n × Slot n // Adjoins o p.1 p.2} = 27 * Fintype.card (Vertex n) := by
  have e := Equiv.ofBijective _ (show Function.Bijective (encode o) from
    ⟨encode_injective o,encode_surjective o⟩)
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_sum, dart_count, Fintype.card_fin]
  omega

theorem euler :
    2 * (Fintype.card (Slot n) + Fintype.card (Sheet n)) =
      Fintype.card {p : Slot n × Slot n // Adjoins o p.1 p.2} + 4 := by
  rw [directed_edges, Fintype.card_sum, Fintype.card_prod (Vertex n) Panel, Fintype.card_prod,
    corner_count, panel_count, vertex_count, facet_count]
  omega

end Flare.Stack
