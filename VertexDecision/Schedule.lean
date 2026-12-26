import VertexDecision.Forward

namespace VertexDecision.Array

inductive Task
  | unit (i : ℕ)
  | diagonal (i j : ℕ)
  | sum (i j : ℕ)
  | bar (i j : ℕ) (long : Bool)
  deriving DecidableEq, Repr

variable {n m : ℕ}

def Equation.tasks (j : Fin m) : Equation (Fin n) → List Task :=
  let r := n+3*j.val
  fun q => match q with
  | .one i => [.unit i.val]
  | .add i l z => [.diagonal r i.val, .diagonal (r+1) l.val, .diagonal z.val r, .sum r r]
  | .inv i l => [.diagonal i.val r, .diagonal (r+2) l.val, .sum r r, .diagonal r (r+1),
      .sum (r+1) (r+1), .bar r (r+2) true, .bar (r+1) (r+2) false]

def schedule (Q : Fin m → Equation (Fin n)) :=
  (List.finRange m).flatMap fun j => (Q j).tasks j

theorem scheduled (Q : Fin m → Equation (Fin n)) (t : Task) :
    t ∈ schedule Q ↔ ∃ j, t ∈ (Q j).tasks j := by
  simp [schedule]

def Task.fits (n N : ℕ) : Task → Prop
  | .unit i => i < n ∧ i < N
  | .diagonal i j | .bar i j _ => i < N ∧ j < N
  | .sum i j => i+1 < N ∧ j < N

theorem legal (Q : Fin m → Equation (Fin n)) {t : Task} (h : t ∈ schedule Q) :
    t.fits n (n+3*m) := by
  obtain ⟨j,u⟩ := (scheduled Q _).mp h
  generalize Q j = q at u
  cases q <;> simp [Equation.tasks] at u
  · subst t; simp only [Task.fits]; omega
  · rcases u with rfl|rfl|rfl|rfl <;> simp only [Task.fits] <;> omega
  · rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Task.fits] <;> omega

theorem task_count (Q : Fin m → Equation (Fin n)) : (schedule Q).length ≤ 7*m := by
  have h (xs : List (Fin m)) :
      (xs.flatMap fun j => (Q j).tasks j).length ≤ 7*xs.length := by
    induction xs with
    | nil => simp
    | cons j js ih =>
      have e : ((Q j).tasks j).length ≤ 7 := by cases Q j <;> simp [Equation.tasks]
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  simpa [schedule] using h (List.finRange m)

def Task.test (p : Map) (k : ℝ) : Task → Prop
  | .unit i => xx p i = k
  | .diagonal i j => diag p i j
  | .sum i j => across p i j
  | .bar i j long => rod p i j (if long then k else 0)

theorem schedule_iff (Q : Fin m → Equation (Fin n)) (p : Map) (k : ℝ) :
    (∀ t ∈ schedule Q, t.test p k) ↔ ∀ j, (Q j).stations p k j := by
  have a (j : Fin m) (q : Equation (Fin n)) :
      (∀ t ∈ q.tasks j, t.test p k) ↔ q.stations p k j := by
    cases q <;> simp [Equation.tasks,Equation.stations,Task.test]
  simp only [← a,scheduled]
  constructor
  · exact fun h j t u => h t ⟨j,u⟩
  · rintro h t ⟨j,u⟩
    exact h j t u

end VertexDecision.Array
