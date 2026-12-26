import VertexDecision.Blueprint

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Filter _root_.Topology
open scoped Classical

def blend (a b : ℝ) (p : Depth) := (1-p.val)*a + p.val*b

theorem blend_fst (a b : V3) (p : Depth) :
    (mix a b p.val).1 = blend a.1 b.1 p := rfl

def testDepth {n : ℕ} (i : Fin n) : Depth :=
  ⟨(i.val+1 : ℝ)/(n+1),by positivity,
    (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.succ_lt_succ i.isLt)⟩

theorem testDepth_injective {n : ℕ} : Function.Injective (fun i : Fin n => (testDepth i).val) := by
  intro i j e
  have h := (div_left_inj₀ (show (n:ℝ)+1 ≠ 0 by positivity)).mp e
  exact Fin.ext (Nat.cast_injective (add_right_cancel h))

theorem testDepth_q {n : ℕ} (i : Fin n) : ScalarQ (testDepth i).val := by
  exact ⟨(i.val+1:ℚ)/(n+1),by simp [testDepth]⟩

theorem blend_inj {a b : ℝ} (ne : a ≠ b) {s t : Depth} (e : blend a b s = blend a b t) :
    s.val = t.val := by
  unfold blend at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (s.val-t.val)*(a-b) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr ne))

theorem blend_ne {a b : ℝ} (ne : a ≠ b) (p : Depth) :
    blend a b p ≠ a ∧ blend a b p ≠ b := by
  unfold blend
  constructor
  · intro e
    exact mul_ne_zero p.lo.ne' (sub_ne_zero.mpr ne) (by linarith : p.val*(a-b)=0)
  · intro e
    exact mul_ne_zero p.rest.ne' (sub_ne_zero.mpr ne) (by linarith : (1-p.val)*(a-b)=0)

theorem blend_clear {a b : ℝ} (ne : a ≠ b) {S : Set ℝ} (fin : S.Finite) :
    ∃ p : Depth, ScalarQ p.val ∧ blend a b p ∉ S := by
  let _ := fin.fintype
  let n := Fintype.card S + 1
  by_contra! e
  let f (i : Fin n) : S := ⟨blend a b (testDepth i),e _ (testDepth_q i)⟩
  have inj : Function.Injective f := by
    intro i j h
    exact testDepth_injective (blend_inj ne (congrArg Subtype.val h))
  have no := Fintype.card_le_of_injective f inj
  simp [n] at no

variable {I : Type} {a b c : I → ℝ}

theorem blend_batch [Fintype I] {S : Set ℝ} (fin : S.Finite) (ne : ∀ i, a i ≠ b i) :
    ∃ p : I → Depth, (∀ i, ScalarQ (p i).val) ∧ (∀ i, blend (a i) (b i) (p i) ∉ S) ∧
      Function.Injective (fun i => blend (a i) (b i) (p i)) := by
  have partials (s : Finset I) :
      ∃ p : I → Depth, (∀ i ∈ s, ScalarQ (p i).val) ∧ (∀ i ∈ s, blend (a i) (b i) (p i) ∉ S) ∧
        Set.InjOn (fun i => blend (a i) (b i) (p i)) (s : Set I) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => testDepth (0 : Fin 1),by simp,by simp,by simp⟩
    | @insert i s n ih =>
      obtain ⟨p,q,x,z⟩ := ih
      let T := (fun j => blend (a j) (b j) (p j)) '' (s : Set I)
      have t : T.Finite := s.finite_toSet.image _
      obtain ⟨k,h,m⟩ := blend_clear (ne i) (fin.union t)
      let u := Function.update p i k
      have a₁ : u i = k := Function.update_self ..
      have a₂ (j) (e : j ∈ s) : u j = p j :=
        Function.update_of_ne (show j ≠ i from fun y => n (y ▸ e)) _ _
      have apart (j) (e : j ∈ s) : blend (a i) (b i) (u i) ≠ blend (a j) (b j) (u j) := by
        rw [a₁,a₂ j e]
        exact fun r => m (.inr ⟨_,e,r.symm⟩)
      refine ⟨u,?_,?_,?_⟩
      · intro j e
        rcases Finset.mem_insert.mp e with rfl|e
        · rw [a₁];exact h
        rw [a₂ j e];exact q _ e
      · intro j e
        rcases Finset.mem_insert.mp e with rfl|e
        · rw [a₁];exact fun r => m (.inl r)
        rw [a₂ j e];exact x _ e
      intro j e l r s'
      dsimp only at s'
      rcases Finset.mem_insert.mp e with ej|ej <;> rcases Finset.mem_insert.mp r with el|el
      · exact ej.trans el.symm
      · rw [ej] at s'; exact (apart l el s').elim
      · rw [el] at s'; exact (apart j ej s'.symm).elim
      rw [a₂ j ej,a₂ l el] at s'
      exact z ej el s'
  simpa only [Finset.mem_univ,forall_const,Finset.coe_univ,Set.injOn_univ] using partials Finset.univ

end VertexDecision.Cap.Patch
