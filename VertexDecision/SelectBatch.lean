import VertexDecision.SelectProfile
import VertexDecision.ProfileBatch

namespace VertexDecision.Cap.Patch.Select
variable {I : Type} [DecidableEq I] (F : I → Input) (S : List ℚ)

def banned (steps : List I) (p : I → Script) : List ℚ :=
  S ++ steps.flatMap (fun i => (List.finRange 5).map ((F i).mark (p i)))

def batch : List I → I → Script
  | [] => fun i => (F i).run S
  | i::steps =>
    let p := batch steps
    Function.update p i ((F i).run (banned F S steps p))

omit [DecidableEq I] in
theorem banned_length (steps : List I) (p : I → Script) :
    (banned F S steps p).length = S.length+5*steps.length := by
  induction steps with
  | nil => simp [banned]
  | cons i t ih =>
    simp only [banned,List.length_append,List.flatMap_cons,List.length_map,
      List.length_finRange,List.length_cons] at ih ⊢
    omega

omit [DecidableEq I] in
theorem banned_mem (steps : List I) (p : I → Script) (j : I) (u : j ∈ steps) (m : Row) :
    (F j).mark (p j) m ∈ banned F S steps p :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨j,u,List.mem_map.mpr ⟨m,by simp,rfl⟩⟩)

theorem batch_partial (ok : ∀ i, (F i).spread) (steps : List I) :
    let p := batch F S steps
    (∀ i ∈ steps, Profile.Cost (S.length+5*steps.length+6) (p i).read ∧
      (F i).d (p i) ∉ S ∧ ∀ m, (F i).mark (p i) m ∉ S) ∧
    ∀ i ∈ steps, ∀ j ∈ steps, ∀ m n, (F i).mark (p i) m = (F j).mark (p j) n → i = j ∧ m = n := by
  induction steps with
  | nil => simp
  | cons i t ih =>
    let a := batch F S t
    let u := batch F S (i::t)
    let B := banned F S t a
    have ne := (F i).run_correct B (ok i)
    have new : u i = (F i).run B := Function.update_self ..
    have old (j : I) (k : j ≠ i) : u j = a j := Function.update_of_ne k _ _
    have clear (j) (v : j ∈ t) (k : j ≠ i) (m n : Row) :
        (F i).mark (u i) m ≠ (F j).mark (u j) n := by
      rw [new,old j k]
      intro e
      exact ne.2.2 m (e.symm ▸ banned_mem F S t a j v n)
    change (∀ x ∈ i::t, Profile.Cost (S.length+5*(i::t).length+6) (u x).read ∧
      (F x).d (u x) ∉ S ∧ ∀ m, (F x).mark (u x) m ∉ S) ∧
      ∀ x ∈ i::t, ∀ y ∈ i::t, ∀ m n, (F x).mark (u x) m = (F y).mark (u y) n → x = y ∧ m = n
    constructor
    · intro j e
      by_cases g : j = i
      · subst j
        rw [new]
        refine ⟨((F i).run_cost B).mono ?_,fun k => ne.1 (List.mem_append_left _ k),
          fun m k => ne.2.2 m (List.mem_append_left _ k)⟩
        rw [show B.length = _ from banned_length F S t a,List.length_cons]
        omega
      rw [old j g]
      have l := ih.1 j ((List.mem_cons.mp e).resolve_left g)
      exact ⟨l.1.mono (by rw [List.length_cons];omega),l.2⟩
    intro x hx y hy m n eq
    by_cases g : x=i
    · subst x
      by_cases h : y=i
      · subst y
        rw [new] at eq
        exact ⟨rfl,ne.2.1 eq⟩
      exact (clear _ ((List.mem_cons.mp hy).resolve_left h) h m n eq).elim
    have x0 := (List.mem_cons.mp hx).resolve_left g
    by_cases h : y=i
    · subst y
      exact (clear _ x0 g n m eq.symm).elim
    rw [old x g,old y h] at eq
    exact ih.2 x x0 y ((List.mem_cons.mp hy).resolve_left h) m n eq

theorem batch_correct {S0 : Set ℝ} {P : I → Profile}
    (steps : List I) (full : ∀ i, i ∈ steps)
    (p : ∀ i, P i = (F i).read) (good : ∀ i, (P i).spread)
    (seen : ∀ x : ℚ, (x:ℝ) ∈ S0 → x ∈ S) :
    let t := fun i => (batch F S steps i).read
    (∀ i, Profile.Cost (S.length+5*steps.length+6) (t i) ∧
      (t i).rates = (fun _ _ => 1) ∧ (P i).d (t i) ∉ S0 ∧ (∀ m, (P i).mark (t i) m ∉ S0)) ∧
      (∀ i j m n, (P i).mark (t i) m = (P j).mark (t j) n → i = j ∧ m = n) := by
  have spread (i) : (F i).spread := (F i).spread_iff.mp (p i ▸ good i)
  have h := batch_partial F S spread steps
  constructor
  · intro i
    have g := h.1 i (full i)
    rw [p i]
    exact ⟨g.1,rfl,fun v => g.2.1 (seen _ (by rw [Input.d_cast];exact v)),
      fun m v => g.2.2 m (seen _ (by rw [Input.mark_cast];exact v))⟩
  intro i j m n v
  rw [p i,p j,← Input.mark_cast,← Input.mark_cast] at v
  exact h.2 i (full i) j (full j) m n (Rat.cast_injective v)

end VertexDecision.Cap.Patch.Select
