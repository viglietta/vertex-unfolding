import Flare.Pattern

namespace Flare.Stack

open Sections
open scoped Classical

variable {n : ℕ} (o : Order n)

private def slotBit (f : Facet n) (v : Vertex n) (i : Fin 3) : Bool :=
  decide (i = if Inc f (neighbor v 0) then 0 else 1)

private theorem slotBit_inj {f : Facet n} {v : Vertex n} {x y : Corner}
    (hx : holds o f v x) (hy : holds o f v y)
    (e : slotBit f v (o v (index x)) = slotBit f v (o v (index y))) : x = y := by
  obtain ⟨k,rfl⟩ := (inc_iff _ _).mp hx.2.1
  have distinct : ∀ i j k : Fin 3, k ≠ i → k ≠ j →
      (i = (if k ≠ 0 then 0 else 1) ↔ j = (if k ≠ 0 then 0 else 1)) → i = j := by decide
  have ix := (inc_neighbor _ _ _).mp hx.2.2
  have iy := (inc_neighbor _ _ _).mp hy.2.2
  have eq : o v (index x) = o v (index y) := by
    apply distinct _ _ k ix iy
    simpa [slotBit,inc_neighbor] using e
  exact (tip_index _ hx.1).symm.trans ((congrArg tip ((o v).injective eq)).trans (tip_index _ hy.1))

private theorem core_sides {A : Type} [Fintype A] (f : Facet n) (code : Vertex n → A)
    (inj : ∀ v w, Inc f v → Inc f w → code v = code w → v = w) :
    Fintype.card {x : Slot n // Uses o (.inl f) x} ≤ Fintype.card A * 2 := by
  let enc : {x : Slot n // Uses o (.inl f) x} → A × Bool := fun x =>
    (code x.val.1, slotBit f x.val.1 (o x.val.1 (index x.val.2)))
  have h : Function.Injective enc := by
    rintro ⟨⟨v,a⟩,ha⟩ ⟨⟨w,b⟩,hb⟩ e
    have eq := inj v w ha.2.1 hb.2.1 (congrArg Prod.fst e)
    subst w
    exact Subtype.ext (Prod.ext rfl (slotBit_inj o ha hb (congrArg Prod.snd e)))
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective enc h

theorem cap_sides (s : Bool) :
    Fintype.card {x : Slot n // Uses o (.inl (.inl s)) x} ≤ 8 := by
  have h := core_sides o (.inl s) Prod.snd (by
    intro v w hv hw e
    change v.1.val = _ at hv
    change w.1.val = _ at hw
    exact Prod.ext (Fin.ext (hv.trans hw.symm)) e)
  simpa [Fintype.card_prod] using h

private def sideCode (j : Level n) (v : Vertex n) : Fin 3 × Bool :=
  (⟨v.1.val % 3,by omega⟩, other j v)

private theorem side_inj (j : Level n) (s : Bool) (v w : Vertex n)
    (hv : Inc (.inr (j,s)) v) (hw : Inc (.inr (j,s)) w)
    (e : sideCode j v = sideCode j w) : v = w := by
  apply Prod.ext
  · have a : near j v.1 := hv.1
    have b : near j w.1 := hw.1
    unfold near at a b
    have c : v.1.val % 3 = w.1.val % 3 := congrArg Fin.val (congrArg Prod.fst e)
    apply Fin.ext
    omega
  · have a : signAt j v = signAt j w := hv.2.symm.trans hw.2
    have b : other j v = other j w := congrArg Prod.snd e
    unfold signAt at a
    unfold other at b
    by_cases even : j.val % 2 = 0
    · simp only [ite_eq_left even] at a b
      exact Prod.ext a b
    · simp only [ite_eq_right even] at a b
      exact Prod.ext b a

theorem panel_sides (v : Vertex n) (p : Panel) :
    Fintype.card {x : Slot n // Uses o (.inr (v,p)) x} ≤ 4 := by
  let enc : {x : Slot n // Uses o (.inr (v,p)) x} → {i // i ∈ vertices p} :=
    fun x => ⟨x.val.2,x.property.2⟩
  have inj : Function.Injective enc := by
    rintro ⟨⟨a,x⟩,ha⟩ ⟨⟨b,y⟩,hb⟩ e
    exact Subtype.ext (Prod.ext (ha.1.symm.trans hb.1) (congrArg Subtype.val e))
  have small : ∀ q, Fintype.card {i // i ∈ vertices q} ≤ 4 := by decide
  exact (Fintype.card_le_of_injective enc inj).trans (small p)

theorem sides (f : Sheet n) : Fintype.card {x : Slot n // Uses o f x} ≤ 12 := by
  rcases f with (s | ⟨j,s⟩) | ⟨v,p⟩
  · exact (cap_sides o s).trans (by decide)
  · simpa [Fintype.card_prod] using core_sides o (.inr (j,s)) (sideCode j) (side_inj j s)
  · exact (panel_sides o v p).trans (by decide)

end Flare.Stack
