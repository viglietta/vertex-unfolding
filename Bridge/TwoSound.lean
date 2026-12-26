import Bridge.TwoRows

namespace Bridge.TwoRows
open Complexity SAT ThreeSAT SingleCut SourceFlip
set_option maxHeartbeats 700000

variable {n : Nat} {I F : CNF} {a b : Assignment}

theorem keepX (p : Legal n I F a) (q : Legal n I F b) (h : Near a b)
    (u : a 1 = true) (v : b 1 = true) : AgreesBelow n (X a) (X b) := by
  intro i hi
  obtain ⟨k,hk⟩ := h
  by_cases e : 5+i = k
  · rw [p.xlock u i hi,q.xlock v i hi]
    exact hk _ (by omega)
  · exact hk _ e

theorem keepY (p : Legal n I F a) (q : Legal n I F b) (h : Near a b)
    (u : a 2 = true) (v : b 2 = true) : AgreesBelow n (Y n a) (Y n b) := by
  intro i hi
  obtain ⟨k,hk⟩ := h
  by_cases e : 5+(n+i) = k
  · rw [p.ylock u i hi,q.ylock v i hi]
    exact hk _ (by omega)
  · exact hk _ e

theorem shared (p : Legal n I F a) (q : Legal n I F b) (h : Near a b) :
    (a 3 = false ∧ b 3 = false) ∨ (a 1 = true ∧ b 1 = true) ∨ (a 2 = true ∧ b 2 = true) := by
  obtain ⟨k,hk⟩ := h
  have x := p.live
  have y := q.live
  have l := p.right
  have r := q.right
  have same (i : Nat) : i = k ∨ a i = b i := if t : i = k then .inl t else .inr (hk i t)
  have one := same 1
  have two := same 2
  have three := same 3
  grind

structure Reading (n : Nat) (I F : CNF) (E : Assignment → Prop) (P : Prop) : Prop where
  ext : ∀ x y, AgreesBelow n x y → (E x ↔ E y)
  init : ∀ x, evalCNF x I = true → (E x ↔ P)
  step : ∀ x, evalCNF x F = true → (E x ↔ E (fun i => x (n+i)))
  yes : ∀ x, x 1 = true → E x

variable {E : Assignment → Prop} {P : Prop} (R : Reading n I F E P)

def meaning (n : Nat) (E : Assignment → Prop) (P : Prop) (a : Assignment) : Prop :=
  if a 3 then (if a 1 then E (X a) else E (Y n a)) else P

include R

theorem labelX (p : Legal n I F a) (u : a 1 = true) :
    meaning n E P a ↔ E (X a) := by
  cases h : a 3
  · simpa [meaning,h] using (R.init _ (p.init u h)).symm
  · simp [meaning,h,u]

theorem labelY (p : Legal n I F a) (u : a 2 = true) :
    meaning n E P a ↔ E (Y n a) := by
  cases h : a 1
  · simp [meaning,h,p.right u]
  rw [labelX R p h]
  cases k : a 4
  · exact R.step _ (p.step h u k)
  · exact R.ext _ _ (p.copy h u k)

theorem stable (h : Step (system n I F) a b) : meaning n E P a ↔ meaning n E P b := by
  obtain ⟨ha,hb,d⟩ := h
  have p := (valid n I F a).mp ha
  have q := (valid n I F b).mp hb
  rcases shared p q d with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · simp [meaning,u,v]
  · rw [labelX R p u,labelX R q v]
    exact R.ext _ _ (keepX p q d u v)
  · rw [labelY R p u,labelY R q v]
    exact R.ext _ _ (keepY p q d u v)

theorem invariant (h : Reach (Step (system n I F)) a b) :
    meaning n E P a ↔ meaning n E P b := by
  induction h with
  | refl => rfl
  | step e _ ih => exact (stable R e).trans ih

theorem sound (start : a 3 = false) (ok : evalCNF a (system n I F) = true)
    (h : Reach (Step (system n I F)) a b) (mark : b 0 = true) : P := by
  have endOK : evalCNF b (system n I F) = true := by
    clear start mark
    induction h with
    | refl => exact ok
    | step e _ ih => exact ih e.2.1
  have p := (valid n I F b).mp endOK
  have m := p.mark mark
  have yes := (labelX R p m.2.1).mpr (R.yes _ m.2.2)
  simpa [meaning,start] using (invariant R h).mpr yes

end Bridge.TwoRows
