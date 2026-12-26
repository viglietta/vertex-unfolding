import VertexDecision.Profile

noncomputable section
namespace VertexDecision.Cap.Patch.Profile
open Flare
open scoped Classical

variable {I : Type} [Fintype I] (F : I → Profile)

def vacant : Pattern :=
  let s := testDepth (0 : Fin 1)
  ⟨s,s,⟨s,s,s,s,s,s⟩,fun _ _ => 1⟩

theorem choose_all_cost (e : ∀ i, (F i).spread) {S : Set ℝ} (fin : S.Finite) :
    ∃ p : I → Pattern,
      (∀ i, Cost (S.ncard+5*Fintype.card I+6) (p i) ∧ (p i).rates = (fun _ _ => 1) ∧ (F i).d (p i) ∉ S ∧
        (∀ m, (F i).mark (p i) m ∉ S)) ∧
      (∀ i j m n, (F i).mark (p i) m = (F j).mark (p j) n → i = j ∧ m = n) := by
  have partials (s : Finset I) :
      ∃ p : I → Pattern,
        (∀ i ∈ s, Cost (S.ncard+5*Fintype.card I+6) (p i) ∧ (p i).rates = (fun _ _ => 1) ∧ (F i).d (p i) ∉ S ∧
          (∀ m, (F i).mark (p i) m ∉ S)) ∧
        (∀ i ∈ s, ∀ j ∈ s, ∀ m n, (F i).mark (p i) m = (F j).mark (p j) n → i = j ∧ m = n) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => vacant,by simp,by simp⟩
    | @insert i s n ih =>
      obtain ⟨p,x,z⟩ := ih
      let T := Set.range (fun j : I × Row => (F j.1).mark (p j.1) j.2)
      have t : T.Finite := Set.finite_range _
      obtain ⟨k,q,u,a,b,c⟩ := (F i).choose_cost (e i) (fin.union t)
      have ub : T.ncard ≤ 5*Fintype.card I := by
        have r := range_cost (fun j : I × Row => (F j.1).mark (p j.1) j.2)
        simpa [Row,mul_comm] using r
      have cost := q.mono (show (S ∪ T).ncard+6 ≤ S.ncard+5*Fintype.card I+6 by
        have h := Set.ncard_union_le S T
        omega)
      let v := Function.update p i k
      have a₁ : v i = k := Function.update_self ..
      have a₂ (j) (h : j ∈ s) : v j = p j :=
        Function.update_of_ne (show j ≠ i from fun y => n (y ▸ h)) _ _
      have apart (j) (h : j ∈ s) (r l : Row) :
          (F i).mark (v i) r ≠ (F j).mark (v j) l := by
        rw [a₁,a₂ j h]
        exact fun w => c r (.inr ⟨(j,l),w.symm⟩)
      refine ⟨v,?_,?_⟩
      · intro j h
        rcases Finset.mem_insert.mp h with rfl|h
        · rw [a₁]
          exact ⟨cost,u,fun r => a (.inl r),fun m r => c m (.inl r)⟩
        rw [a₂ j h]
        exact x _ h
      intro j h l r w y eq
      rcases Finset.mem_insert.mp h with ej|ej <;> rcases Finset.mem_insert.mp r with el|el
      · rw [ej,el,a₁] at eq
        exact ⟨ej.trans el.symm,b eq⟩
      · rw [ej] at eq; exact (apart l el _ _ eq).elim
      · rw [el] at eq; exact (apart j ej _ _ eq.symm).elim
      rw [a₂ j ej,a₂ l el] at eq
      exact z j ej l el w y eq
  simpa only [Finset.mem_univ,forall_const] using partials Finset.univ

theorem choose_all (e : ∀ i, (F i).spread) {S : Set ℝ} (fin : S.Finite) :
    ∃ p : I → Pattern,
      (∀ i, Exact (p i) ∧ (p i).rates = (fun _ _ => 1) ∧ (F i).d (p i) ∉ S ∧
        (∀ m, (F i).mark (p i) m ∉ S)) ∧
      (∀ i j m n, (F i).mark (p i) m = (F j).mark (p j) n → i = j ∧ m = n) := by
  obtain ⟨p,q,h⟩ := choose_all_cost F e fin
  exact ⟨p,fun i => ⟨(q i).1.exact,(q i).2⟩,h⟩

theorem built (p : Pattern) (a b c : V3) (z : ℝ) (mixed : Bool) (m : Row) :
    ((p.build a b c z mixed).mark m).1 = (Profile.mk a.1 b.1 c.1 mixed).mark p m := by
  have eq (a b : V3) : mix a b 0 = a := by simp [mix]
  cases mixed <;> rcases (by decide : ∀ m : Row, m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4) m with
    rfl|rfl|rfl|rfl|rfl
  all_goals
    first | rfl | simp only [Pattern.build,Blueprint.mark,Blueprint.raw,Blueprint.X,Blueprint.Y,
      Blueprint.Z,Blueprint.W,Blueprint.wDepth,Blueprint.zDepth,↓reduceIte,eq,mark,
      x,y,Profile.z,w]; rfl

end VertexDecision.Cap.Patch.Profile
