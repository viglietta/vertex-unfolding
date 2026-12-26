import VertexDecision.Compilation

noncomputable section
namespace VertexDecision.Restrict
open VertexDecision.Array RealSystem

variable {V W : Type} {G : List (Gate V)} {n : ℕ} {w : V → ℝ} {vars : List V}

def constants (j : Fin 5) : ℝ :=
  match j.val with
  | 0 => 1
  | 1 => 1/2
  | 2 => 3/2
  | 3 => 3/4
  | _ => 7/4

def witness (w : V → ℝ) (G : List (Gate V)) (n : ℕ) : Var V G.length n → ℝ
  | .inl j => constants j
  | .inr (.inl (i,false)) => Center (rate n*w i)
  | .inr (.inl (i,true)) => Center (-(rate n*w i))
  | .inr (.inr (.inl j)) => Center (rate j.val)
  | .inr (.inr (.inr (.inl (j,t)))) => stepValues j.val t
  | .inr (.inr (.inr (.inr (j,v)))) => values (rate n) w (G.get j) v

theorem witness_good (ok : Bounded w (bound n)) (i : Var V G.length n) :
    Good (witness w G n i) := by
  have small (x : V) := (small_iff n _).mpr (ok x)
  rcases i with j|⟨x,z⟩|j|⟨j,t⟩|⟨j,v⟩
  · fin_cases j <;> norm_num [witness,constants,Good]
  · cases z
    · exact (small x).good
    · exact (small x).neg.good
  · exact (small_rate j.val).good
  · exact step_good j.val t
  · exact values_good (small_rate n) small v

theorem witness_runs (complete : ∀ i, i ∈ vars)
    (ok : Bounded w (bound n)) (sat : Solves G w) :
    Runs (witness w G n) (compileWith vars G n) := by
  let X := witness w G n
  have small (x : V) := (small_iff n _).mpr (ok x)
  have hc : X (fixed 3) = 3/4 := rfl
  have hk : X (fixed 2) = 3/2 := rfl
  apply (runs_iff complete X).mpr
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [init,Equation.holds,X,witness,clock,fixed,constants,rate_zero,Center]
  · intro x
    change Center (rate n*w x)+Center (-(rate n*w x)) = 3/2
    unfold Center
    ring
  · intro j
    exact run_step (n := j.val) hc hk rfl rfl (fun _ => rfl)
  · intro j
    apply encode_holds (small_rate n) small hc hk rfl (fun _ => rfl) (fun _ => rfl)
    exact sat _ (List.get_mem _ _)

def recover {m : ℕ} (X : Var V m n → ℝ) (i : V) := (X (src i)-3/4)/rate n

theorem recover_spec {X : Var V G.length n → ℝ}
    (complete : ∀ i, i ∈ vars) (good : ∀ i, Good (X i))
    (runs : Runs X (compileWith vars G n)) :
    Solves G (recover X) ∧ Bounded (recover X) (bound n) := by
  obtain ⟨base,mirror,advance,sat⟩ := (runs_iff complete X).mp runs
  obtain ⟨hc,hk,rates⟩ := clock_value base advance
  let u := recover X
  have eq (i : V) : rate n*u i = X (src i)-3/4 :=
    mul_div_cancel₀ _ (rate_pos n).ne'
  have hu (i : V) : X (src i) = Center (rate n*u i) := by rw [eq,Center]; ring
  constructor
  · intro g hg
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
    exact decode_holds (rate_pos n) hc hk (rates (Fin.last n)) hu (sat j)
  · intro i
    change |u i| ≤ bound n
    rw [←small_iff,eq,Small,abs_le]
    exact ⟨by linarith [(good (src i)).1],by linarith [(good (alt i)).1,mirror i]⟩

theorem list_iff (E : List (Equation W)) (X : W → ℝ) :
    (∀ j, (E.get j).holds X) ↔ Runs X E := by
  constructor
  · intro h e he
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp he
    exact h _
  · exact fun h j => h _ (List.get_mem _ _)

theorem compileWith_iff (complete : ∀ i, i ∈ vars) (G : List (Gate V)) (n : ℕ) :
    Satisfiable (compileWith vars G n).get ↔ ∃ w, Solves G w ∧ Bounded w (bound n) := by
  constructor
  · rintro ⟨X,good,sat⟩
    exact ⟨_,recover_spec complete good ((list_iff _ _).mp sat)⟩
  · rintro ⟨w,sat,ok⟩
    exact ⟨witness w G n,witness_good ok,(list_iff _ _).mpr (witness_runs complete ok sat)⟩

theorem compile_iff [Fintype V] (G : List (Gate V)) (n : ℕ) :
    Satisfiable (compile G n).get ↔ ∃ w, Solves G w ∧ Bounded w ((2:ℝ)^(2^n)) :=
  compileWith_iff enumerates G n

end VertexDecision.Restrict
