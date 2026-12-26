import VertexDecision.BaseDegree

noncomputable section
namespace VertexDecision.Cap.Short
open scoped Classical

def x (n k : ℕ) : Fin 3 → ℕ
  | 0 => (k+1)/2
  | 1 => if k % 2 = 0 then k/2 + 1 else n-2-k/2
  | 2 => n-1-k/2

def y (n k : ℕ) (i : Fin 3) := x n k (i+1)

theorem three (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 :=
  (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i

variable {n k j : ℕ}

theorem increasing (h : k+2<n) : x n k 0 < x n k 1 ∧ x n k 1 < x n k 2 ∧ x n k 2 < n := by
  simp only [x]
  split <;> omega

theorem bound (h : k+2<n) (i : Fin 3) : x n k i < n := by
  have := increasing h
  rcases three i with rfl|rfl|rfl <;> omega

theorem corners (h : k+2<n) : Function.Injective (x n k) := by
  have := increasing h
  intro a b e
  rcases three a with rfl|rfl|rfl <;> rcases three b with rfl|rfl|rfl <;> first | rfl | omega

def follows (n a b : ℕ) := a+1=b ∨ a+1=n ∧ b=0

theorem boundary (hn : 3 ≤ n) (i : ℕ) (hi : i<n) :
    ∃ k : ℕ, k+2<n ∧ ∃ a, x n k a=i ∧ follows n i (y n k a) := by
  by_cases e : i+1=n
  · exact ⟨0,by omega,2,by simp [x]; omega,.inr ⟨e,rfl⟩⟩
  by_cases b : 2*i+2<n
  · refine ⟨2*i,by omega,0,?_,.inl ?_⟩
    · simp only [x]; omega
    · change i+1 = x n (2*i) 1
      simp only [x]
      split <;> omega
  by_cases t : 2*i+2=n
  · refine ⟨n-3,by omega,0,?_,.inl ?_⟩
    · simp only [x]; omega
    · change i+1 = x n (n-3) 1
      simp only [x]
      split <;> omega
  refine ⟨min (n-3) (2*(n-i)-3),by omega,1,?_,.inl ?_⟩
  · simp only [x]
    split <;> omega
  · change i+1 = x n (min (n-3) (2*(n-i)-3)) 2
    simp only [x]
    omega

theorem opposite (h : k+2<n) (a : Fin 3) (g : ¬ follows n (x n k a) (y n k a)) :
    ∃ j : ℕ, j+2<n ∧ ∃ b, x n j b = y n k a ∧ y n j b = x n k a ∧
      ¬ follows n (x n j b) (y n j b) := by
  rcases three a with rfl|rfl|rfl
  · change ¬ follows n (x n k 0) (x n k 1) at g
    refine ⟨k+1,?_,2,?_,?_,?_⟩ <;>
      simp only [y,show (2:Fin 3)+1=0 from rfl,show (0:Fin 3)+1=1 from rfl,x,follows] at * <;>
      split_ifs at * <;> omega
  · change ¬ follows n (x n k 1) (x n k 2) at g
    refine ⟨k+1,?_,2,?_,?_,?_⟩ <;>
      simp only [y,show (2:Fin 3)+1=0 from rfl,show (1:Fin 3)+1=2 from rfl,x,follows] at * <;>
      split_ifs at * <;> omega
  · change ¬ follows n (x n k 2) (x n k 0) at g
    by_cases w : k % 2 = 0
    · refine ⟨k-1,by omega,0,?_,?_,?_⟩ <;>
        simp only [y,show (2:Fin 3)+1=0 from rfl,show (0:Fin 3)+1=1 from rfl,x,follows] at * <;>
        (try split_ifs at *) <;> omega
    · refine ⟨k-1,by omega,1,?_,?_,?_⟩ <;>
        simp only [y,show (2:Fin 3)+1=0 from rfl,show (1:Fin 3)+1=2 from rfl,x,follows] at * <;>
        (try split_ifs at *) <;> omega

set_option maxHeartbeats 800000 in
theorem distinct (h : k+2<n) (g : j+2<n) (a b : Fin 3)
    (p : x n k a = x n j b) (q : y n k a = y n j b) : k=j ∧ a=b := by
  rcases three a with rfl|rfl|rfl <;> rcases three b with rfl|rfl|rfl <;>
    simp only [y,show (0:Fin 3)+1=1 from rfl,show (1:Fin 3)+1=2 from rfl,
      show (2:Fin 3)+1=0 from rfl,x] at p q <;>
    (try split_ifs at *) <;> omega

def seat (n i : ℕ) := min (2*i) (2*(n-i)-1)

theorem near (h : k+2<n) (a : Fin 3) :
    k ≤ seat n (x n k a) ∧ seat n (x n k a) ≤ k+2 := by
  rcases three a with rfl|rfl|rfl <;> simp only [x,seat] <;> (try split_ifs) <;> omega

end VertexDecision.Cap.Short
