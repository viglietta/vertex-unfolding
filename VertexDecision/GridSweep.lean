import VertexDecision.ApexGrid

namespace VertexDecision.Cap.Patch.GridSweep
open Flare Flare.Sections

variable {I J : Type} {n : ℕ}

abbrev Check (I J : Type) := (Fin 3 × I) ⊕ J
abbrev Score (I J : Type) (n : ℕ) := (I → Fin n) → I → Fin n → Check I J → Bool

def inspect (q : Score I J n) (rows : List (Check I J)) (i : I) (a : I → Fin n) (r : Fin n) :=
  rows.all (q a i r)

def first (q : Score I J n) (rows : List (Check I J)) (i : I) (a : I → Fin n) :=
  ((List.finRange n).find? (inspect q rows i a)).getD (a i)

def sweep [DecidableEq I] (q : Score I J n) (rows : List (Check I J))
    (init : Fin n) : List I → I → Fin n
  | [] => fun _ => init
  | i :: t =>
    let a := sweep q rows init t
    Function.update a i (first q rows i a)

def calls (rows : List (Check I J)) (size : ℕ) : List I → ℕ
  | [] => 0
  | _ :: t => size * rows.length + calls rows size t

theorem calls_eq (rows : List (Check I J)) (size : ℕ) (steps : List I) :
    calls rows size steps = size * rows.length * steps.length := by
  induction steps with
  | nil => simp [calls]
  | cons i t ih => simp [calls,ih,Nat.mul_succ,Nat.add_comm]

variable (f : I → Fin n → Frame) (L : J → Form)

noncomputable def form (a : I → Fin n) : Check I J → Form :=
  Sum.elim (fun e => (f e.2 (a e.2)).ridge e.1) L

def Correct (q : Score I J n) := ∀ a i r e, q a i r e = true ↔
  (form f L a e).atPt (f i r).D ≠ 0

variable [Fintype I] [Fintype J] [DecidableEq I] {f L} {q : Score I J n}
    (rows : List (Check I J)) (full : ∀ l, l ∈ rows)
    (b : Correct f L q)
    (k : 3*Fintype.card I + Fintype.card J < n)
    (axial : ∀ i, Vertical (fun j => (f i j).D))
    (inside : ∀ i j, (f i j).Internal) (graph : ∀ j, (L j).c ≠ 0)

include b k axial inside graph full

omit [DecidableEq I] in
theorem first_ok (a : I → Fin n) (i : I) (e : Check I J) :
    (form f L a e).atPt (f i (first q rows i a)).D ≠ 0 := by
  have all (j : Check I J) : (form f L a j).c ≠ 0 := by
    rcases j with ⟨z,t⟩|j
    · exact Frame.ridge_graph _ (inside t (a t)) z
    exact graph j
  have count : Fintype.card (Check I J) < n := by simpa [Check] using k
  obtain ⟨r,hr⟩ := (axial i).avoid (form f L a) all count
  have ok : inspect q rows i a r = true := List.all_eq_true.mpr fun l _ => (b a i r l).mpr (hr l)
  unfold first
  cases g : (List.finRange n).find? (inspect q rows i a) with
  | none =>
    have bad := List.find?_eq_none.mp g r (by simp)
    simp [ok] at bad
  | some t =>
    have yes : rows.all (q a i t) = true := by exact (show inspect q rows i a t = true from List.find?_some g)
    exact (b _ _ _ _).mp (List.all_eq_true.mp yes e (full e))

theorem partial_ok (init : Fin n) (steps : List I) :
    let a := sweep q rows init steps
    (∀ i ∈ steps, ∀ j, (L j).atPt (f i (a i)).D ≠ 0) ∧
    ∀ i ∈ steps, ∀ j ∈ steps, i ≠ j → Skew (f i (a i)) (f j (a j)) ∨
      Skew (f j (a j)) (f i (a i)) := by
  induction steps with
  | nil => simp
  | cons i t ih =>
    let a := sweep q rows init t
    let c := sweep q rows init (i::t)
    have r : c i = first q rows i a := Function.update_self ..
    have old (j : I) (e : j ≠ i) : c j = a j := Function.update_of_ne e _ _
    have edge (j : I) (e : j ≠ i) : Skew (f j (c j)) (f i (c i)) := by
      rw [r,old j e]
      exact fun z => first_ok rows full b k axial inside graph a i (.inl (z,j))
    refine ⟨?_,?_⟩
    · intro x h j
      change (L j).atPt (f x (c x)).D ≠ 0
      by_cases e : x = i
      · subst x
        rw [r]
        exact first_ok rows full b k axial inside graph a i (.inr j)
      rw [old x e]
      exact ih.1 x ((List.mem_cons.mp h).resolve_left e) j
    intro x p y u e
    change Skew (f x (c x)) (f y (c y)) ∨ Skew (f y (c y)) (f x (c x))
    by_cases l : x = i
    · subst x
      exact .inr (edge y e.symm)
    by_cases v : y = i
    · subst y
      exact .inl (edge x e)
    rw [old x l,old y v]
    exact ih.2 x ((List.mem_cons.mp p).resolve_left l) y ((List.mem_cons.mp u).resolve_left v) e

theorem correct (init : Fin n) (steps : List I) (covers : ∀ i, i ∈ steps) :
    let a := sweep q rows init steps
    (∀ i j, (L j).atPt (f i (a i)).D ≠ 0) ∧
    ∀ i j, i ≠ j → Skew (f i (a i)) (f j (a j)) ∨ Skew (f j (a j)) (f i (a i)) := by
  have z := partial_ok rows full b k axial inside graph init steps
  exact ⟨fun i => z.1 i (covers i),fun i j => z.2 i (covers i) j (covers j)⟩

end VertexDecision.Cap.Patch.GridSweep
