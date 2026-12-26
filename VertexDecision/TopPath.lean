import VertexDecision.TopChain

noncomputable section
namespace VertexDecision.Cap.Outline
open Relation
open scoped Classical

variable {V T P : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)

def lead : Option P → Bool × P
  | none => (true,special)
  | some p => (false,p)

def entry (w : Option P) : UpperV V P sel :=
  upperSlot sel (lead special w).1 (lead special w).2 0

def finish (w : Option P) : UpperV V P sel :=
  upperSlot sel (last special w).1 (last special w).2 2

def prevSlot (b : Bool) (p : P) :=
  if b = true ∧ p ≠ special then upperSlot sel false p 2
  else L.ridge sel (host special b p)

def nextSlot (b : Bool) (p : P) :=
  if b = false ∧ p ≠ special then upperSlot sel true p 0
  else L.ridge sel (L.succ (host special b p))

theorem enter_tick (w : Option P) :
    L.Tick special sel w (L.ridge sel w) (entry special sel w) := by
  cases w with
  | none =>
    have e := Tick.enter (L := L) (sel := sel) (special := special) true special (by simp)
    simpa [host,entry,lead] using e
  | some p => exact .enter false p (by simp)

theorem prev_tick (b : Bool) (p : P) :
    L.Tick special sel (host special b p) (L.prevSlot special sel b p) (upperSlot sel b p 0) := by
  unfold prevSlot
  split
  · rename_i h
    obtain ⟨rfl,h⟩ := h
    rw [show host special true p = some p from by simp [host,h]]
    exact .bridge p h
  · exact .enter _ _ (by assumption)

theorem next_tick (b : Bool) (p : P) :
    L.Tick special sel (host special b p) (upperSlot sel b p 2) (L.nextSlot special sel b p) := by
  unfold nextSlot
  split
  · rename_i h
    obtain ⟨rfl,h⟩ := h
    exact .bridge p h
  · rename_i h
    have e : last special (host special b p) = (b,p) := by
      cases b <;> by_cases eq : p = special <;> simp_all [host,last]
    have t := Tick.exit (L := L) (special := special) (sel := sel) (host special b p)
    rw [e] at t
    exact t

variable {B U : Type} [Fintype P] (C : Walls.Base L.perm B U)

include C in
theorem ridge_distinct (w : Option P) : L.ridge sel w ≠ L.ridge sel (L.succ w) :=
  (L.ridge_inj sel).ne (Walls.no_loop C w).symm

include C in
theorem low_neighbor {w : Option P} {y : UpperV V P sel}
    (a : L.Tick special sel w (L.ridge sel w) y ∨ L.Tick special sel w y (L.ridge sel w)) :
    y = entry special sel w := by
  generalize eq : L.ridge sel w = x at a
  rcases a with t|t <;> cases t <;> try exact (L.not_slot sel _ _ _ _ eq).elim
  · rename_i b p h
    cases b <;> by_cases e : p = special <;> simp_all [entry,lead,host]
  · exact (L.ridge_distinct sel C _ eq).elim

include C in
theorem high_neighbor {w : Option P} {y : UpperV V P sel}
    (a : L.Tick special sel w (L.ridge sel (L.succ w)) y ∨
      L.Tick special sel w y (L.ridge sel (L.succ w))) :
    y = finish special sel w := by
  generalize eq : L.ridge sel (L.succ w) = x at a
  rcases a with t|t <;> cases t <;> try exact (L.not_slot sel _ _ _ _ eq).elim
  · exact (L.ridge_distinct sel C _ eq.symm).elim
  · rfl

omit [Fintype P] in
theorem before_slot {b : Bool} {p : P} {y : UpperV V P sel}
    (a : L.Tick special sel (host special b p) (upperSlot sel b p 0) y ∨
      L.Tick special sel (host special b p) y (upperSlot sel b p 0)) :
    y = L.prevSlot special sel b p ∨ y = upperSlot sel b p 2 := by
  generalize hh : host special b p = w at a
  generalize eq : upperSlot sel b p 0 = x at a
  rcases a with t|t <;> cases t <;> try exact (L.not_slot sel _ _ _ _ eq.symm).elim
  all_goals obtain ⟨i,j,k⟩ := slot_inj sel eq
  all_goals try exact ((by decide : (0:Fin 3) ≠ 2) k).elim
  · exact .inr (by rw [i,j])
  · rename_i u q h
    exact .inl (by rw [i,j,prevSlot,ite_eq_right h])
  · rename_i q h
    exact .inl (by rw [i,j,prevSlot,ite_eq_left ⟨rfl,h⟩])

omit [Fintype P] in
theorem after_slot {b : Bool} {p : P} {y : UpperV V P sel}
    (a : L.Tick special sel (host special b p) (upperSlot sel b p 2) y ∨
      L.Tick special sel (host special b p) y (upperSlot sel b p 2)) :
    y = upperSlot sel b p 0 ∨ y = L.nextSlot special sel b p := by
  generalize hh : host special b p = w at a
  generalize eq : upperSlot sel b p 2 = x at a
  rcases a with t|t <;> cases t <;> try exact (L.not_slot sel _ _ _ _ eq.symm).elim
  all_goals obtain ⟨i,j,k⟩ := slot_inj sel eq
  all_goals try exact ((by decide : (2:Fin 3) ≠ 0) k).elim
  · rename_i q h
    exact .inr (by rw [i,j,nextSlot,ite_eq_left ⟨rfl,h⟩])
  · have h : ¬(b = false ∧ p ≠ special) := by
      rw [i,j]
      cases w <;> simp [last]
    exact .inr (by rw [nextSlot,ite_eq_right h,hh])
  · exact .inl (by rw [i,j])

omit [Fintype P] in
theorem top_reach {w : Option P} (p : UpperV V P sel → Prop)
    (start : p (L.ridge sel w))
    (step : ∀ x y, L.Tick special sel w x y → p x → p y) :
    ∀ x, L.top special sel w x → p x := by
  have left (b : Bool) (a : P) (e : host special b a = w) : p (upperSlot sel b a 0) := by
    subst w
    by_cases h : b = true ∧ a ≠ special
    · obtain ⟨rfl,h⟩ := h
      rw [show host special true a = some a from by simp [host,h]] at start step
      exact step _ _ (.bridge a h) (step _ _ (.gap false a)
        (step _ _ (.enter false a (by simp)) start))
    · exact step _ _ (.enter b a h) start
  have right (b : Bool) (a : P) (e : host special b a = w) : p (upperSlot sel b a 2) := by
    have u := left b a e
    subst w
    exact step _ _ (.gap b a) u
  rintro _ (rfl|rfl|⟨b,a,k,e,h,rfl⟩)
  · exact start
  · exact step _ _ (.exit w) (right _ _ (host_last special w))
  · rcases (by decide : ∀ i : Fin 3, i ≠ 1 → i=0 ∨ i=2) k h with rfl|rfl
    · exact left _ _ e
    · exact right _ _ e

end VertexDecision.Cap.Outline
