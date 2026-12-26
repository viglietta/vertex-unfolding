import VertexDecision.RatGrid
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace VertexDecision.SmallRat
open scoped Classical

variable {W I : Type} [Fintype W] [Fintype I] {n : ℕ}

def trials (W I : Type) [Fintype W] [Fintype I] :=
  Fintype.card (I × Option (W × I)) + 1

theorem escape {N : ℕ} {J : Type} [Fintype J] (k : Fintype.card J < N)
    (f : J → Fin N → ℝ) (g : ∀ j, Function.Injective (f j)) (v : J → ℝ) :
    ∃ i, ∀ j, f j i ≠ v j := by
  by_contra! h
  choose p a using h
  have inj : Function.Injective p := by
    intro i j e
    apply g (p j)
    exact (e ▸ a i : f (p j) i = v (p j)).trans (a j).symm
  have c := Fintype.card_le_of_injective p inj
  rw [Fintype.card_fin] at c
  exact k.not_ge c

theorem distinct (a b : W → ℝ) (f : W → ℝ → I → ℝ)
    (u : ∀ w, |a w| ≤ 2^n) (v : ∀ w, (2^n:ℝ)⁻¹ ≤ b w-a w)
    (p : ∀ w x, a w < x → x < b w → Function.Injective (f w x))
    (l : ∀ w i, Function.Injective (fun x => f w x i)) :
    ∃ t : W → ℝ, (∀ w, SmallRat (2*n+trials W I+1) (t w) ∧ a w < t w ∧ t w < b w) ∧
      (∀ w i, f w (t w) i ≠ 0) ∧
      Function.Injective (fun y : W × I => f y.1 (t y.1) y.2) := by
  choose r inj g using fun w => probes (u w) (v w) (trials W I)
  let F (t : W → Fin (trials W I)) (w : W) := f w (r w (t w))
  have partials (S : Finset W) : ∃ t : W → Fin (trials W I),
      (∀ w ∈ S, ∀ i, F t w i ≠ 0) ∧ ∀ w ∈ S, ∀ z ∈ S, ∀ i j, F t w i = F t z j → w=z ∧ i=j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,Nat.succ_pos _⟩,by simp,by simp⟩
    | @insert x S hs ih =>
      obtain ⟨t,h,d⟩ := ih
      let L := fun j : I × Option (W × I) => fun i => f x (r x i) j.1
      let V := fun j : I × Option (W × I) => j.2.elim 0 fun z => F t z.1 z.2
      obtain ⟨y,hy⟩ := escape (N := trials W I) (Nat.lt_succ_self _) L
        (fun j => (l x j.1).comp (inj x)) V
      let c := Function.update t x y
      have cx : F c x = f x (r x y) := by simp [F,c]
      have ct (w : W) (e : w ∈ S) : F c w = F t w := by
        simp [F,c,Function.update_of_ne (show w ≠ x by rintro rfl;exact hs e)]
      have off (w : W) (e : w ∈ S) (i j : I) : F c x i ≠ F c w j := by
        rw [cx,ct w e]
        exact hy (i,some (w,j))
      refine ⟨c,?_,?_⟩
      · intro w e i
        rcases Finset.mem_insert.mp e with rfl|m
        · rw [cx]
          exact hy (i,none)
        rw [ct w m]
        exact h w m i
      intro w e z s i j
      rcases Finset.mem_insert.mp e with e|e <;> rcases Finset.mem_insert.mp s with s|s
      · rw [e,s,cx]
        exact fun m => ⟨rfl,p _ _ (g x y).1 (g x y).2.1 m⟩
      · rw [e]
        exact fun m => (off z s i j m).elim
      · rw [s]
        exact fun m => (off w e j i m.symm).elim
      rw [ct w e,ct z s]
      exact d w e z s i j
  obtain ⟨t,h,d⟩ := partials Finset.univ
  exact ⟨fun w => r w (t w),fun w => ⟨(g w _).2.2,(g w _).1,(g w _).2.1⟩,
    fun w => h w (Finset.mem_univ _),fun _ _ e =>
    Prod.ext (d _ (Finset.mem_univ _) _ (Finset.mem_univ _) _ _ e).1
      (d _ (Finset.mem_univ _) _ (Finset.mem_univ _) _ _ e).2⟩

end VertexDecision.SmallRat
