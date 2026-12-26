import VertexDecision.Footprint
import VertexDecision.Dispatch
import VertexDecision.General

namespace VertexDecision.Trace
open VertexDecision.Array Slide

variable {m n L : ℕ} {s k : ℝ} {F W : Bodies} {Q : Fin m → Equation (Fin n)}

theorem requested {t : Task} (h : t ∈ schedule Q) : t.slot.used (n+3*m) := by
  have a := legal Q h
  cases t <;> simp [Task.slot,Task.fits,Slot.used] at a ⊢ <;> omega

def body (F W : Bodies) : Node → Pose
  | .main i j => F i j
  | .aux i j => W i j

def Slot.basic (n : ℕ) (F W : Bodies) (s k : ℝ) (a : Slot) :=
  let f := body F W a.left
  let g := body F W a.right
  match a with
  | .across i j => tether s E N f g ∧
      (i < n → j = 0 → lowerStop (k/2) (xx (shifts F) i) ∧ upperStop (2*k) (xx (shifts F) i))
  | .rise _ _ => tether s N E f g
  | .link _ _ => Tie N E (shift f) (shift g)
  | .lower _ _ => Tie (E+N) N (shift f) (shift g)
  | .diagonal i j => i < n → i = j → Tie (E+N) N (shift f) (shift g)
  | .upper _ _ => True

def Slot.test (Q : Fin m → Equation (Fin n)) (F W : Bodies) (s k : ℝ) (a : Slot) :=
  a.basic n F W s k ∧ ∀ t, Task.choose Q a = some t → t.activate F W k

def wired (Q : Fin m → Equation (Fin n)) (F W : Bodies) (s k : ℝ) :=
  Parallel (F 0 0) ∧ ∀ a : Slot, a.used (n+3*m) → a.test Q F W s k

theorem board_wired (h : Board Q F W s k) : wired Q F W s k := by
  refine ⟨h.spine.1,fun a u => ⟨?_,?_⟩⟩
  · cases a with
    | across i j =>
      refine ⟨h.spine.2.2 i u.1 j u.2,?_⟩
      intro e _
      exact ⟨(h.range ⟨i,e⟩).1,(h.range ⟨i,e⟩).2.1⟩
    | rise i j =>
      cases i with
      | zero => exact h.spine.2.1 j u.2
      | succ i => exact (h.cells i u.1 j u.2).1
    | link i j => exact (h.cells i u.1 j u.2).2.1
    | lower i j => exact (h.cells i u.1 j u.2).2.2
    | diagonal i j =>
      intro e z
      subst j
      exact (h.range ⟨i,e⟩).2.2
    | upper => trivial
  · intro t e
    exact h.tasks t (Task.source e).1

theorem wired_board (h : wired Q F W s k) : Board Q F W s k := by
  refine ⟨⟨h.1,?_,?_⟩,?_,?_,?_⟩
  · intro j y
    exact (h.2 (.rise 0 j) ⟨Nat.zero_le _,y⟩).1
  · intro i x j y
    exact (h.2 (.across i j) ⟨x,y⟩).1.1
  · intro i x j y
    exact ⟨(h.2 (.rise (i+1) j) ⟨x,y⟩).1,(h.2 (.link i j) ⟨x,y⟩).1,
      (h.2 (.lower i j) ⟨x,y⟩).1⟩
  · intro i
    have x : i.val < n+3*m := by omega
    obtain ⟨l,r⟩ := (h.2 (.across i.val 0) ⟨x,Nat.zero_le _⟩).1.2 i.isLt rfl
    exact ⟨l,r,(h.2 (.diagonal i.val i.val) ⟨x,x⟩).1 i.isLt rfl⟩
  · intro t ht
    exact (h.2 t.slot (requested ht)).2 t (VertexDecision.Array.Task.get ht)

theorem wired_iff (Q : Fin m → Equation (Fin n)) (r : Scale s k) :
    Satisfiable Q ↔ ∃ F W, wired Q F W s k := by
  rw [board_iff Q r]
  exact exists_congr fun _ => exists_congr fun _ => ⟨board_wired,wired_board⟩

theorem real_iff {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V)
    (pos : 0 < s) (sm : s ≤ 1/10000) :
    (∃ x, t.eval x) ↔ ∃ F W, wired (Reduction.generate t).equations F W s (s^4) :=
  (Reduction.equations_iff t).trans (wired_iff _ (Scale.fourth pos sm))

end VertexDecision.Trace
