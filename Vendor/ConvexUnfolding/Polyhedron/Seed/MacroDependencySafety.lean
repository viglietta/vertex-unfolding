module

public import ConvexUnfolding.Polyhedron.Seed.MacroDependencyLayout

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. A checked finite reverse dependency cover propagates actual
ordinary-expression definedness from outputs to all required registers.
In particular every used inverse has an actually nonzero ordinary denominator. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroDependencyLayout
open CircuitProgram MacroCircuitLift PointwiseEvaluation

def inputs : Instruction → List Nat
  | .constant _ => []
  | .parameter => []
  | .negate a => [a]
  | .add a b => [a,b]
  | .multiply a b => [a,b]
  | .inverse a => [a]

theorem instruction_dependencies (u : Rat) (env : List Node) (ins : Instruction) (n : Node)
    (hi : instruction env ins=some n) (hd : DefinedAt u n.expression) :
    ∀j, j∈inputs ins → DefinedAt u (expressionAt env j) := by
  cases ins with
  | constant q => intro j hj; simp [inputs] at hj
  | parameter => intro j hj; simp [inputs] at hj
  | negate a =>
    unfold instruction at hi
    obtain ⟨x,hx,hn⟩ := Option.bind_eq_some_iff.mp hi
    cases Option.some.inj hn
    intro j hj
    have he : j=a := by simpa [inputs] using hj
    subst j
    simpa [expressionAt,hx,DefinedAt] using hd
  | add a b =>
    unfold instruction at hi
    obtain ⟨x,hx,ht⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨y,hy,hn⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj hn
    change DefinedAt u x.expression ∧ DefinedAt u y.expression at hd
    intro j hj
    have he : j=a ∨ j=b := by simpa [inputs] using hj
    rcases he with rfl|rfl
    · simpa [expressionAt,hx] using hd.1
    · simpa [expressionAt,hy] using hd.2
  | multiply a b =>
    unfold instruction at hi
    obtain ⟨x,hx,ht⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨y,hy,hn⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj hn
    change DefinedAt u x.expression ∧ DefinedAt u y.expression at hd
    intro j hj
    have he : j=a ∨ j=b := by simpa [inputs] using hj
    rcases he with rfl|rfl
    · simpa [expressionAt,hx] using hd.1
    · simpa [expressionAt,hy] using hd.2
  | inverse a =>
    unfold instruction at hi
    obtain ⟨x,hx,hn⟩ := Option.bind_eq_some_iff.mp hi
    split at hn
    next => simp at hn
    next hz =>
      cases Option.some.inj hn
      change DefinedAt u x.expression ∧ value u x.expression≠0 at hd
      intro j hj
      have he : j=a := by simpa [inputs] using hj
      subst j
      simpa [expressionAt,hx] using hd.1

theorem instruction_inverse_nonzero (u : Rat) (env : List Node) (a : Nat) (n : Node)
    (hi : instruction env (.inverse a)=some n) (hd : DefinedAt u n.expression) :
    value u (expressionAt env a)≠0 := by
  unfold instruction at hi
  obtain ⟨x,hx,hn⟩ := Option.bind_eq_some_iff.mp hi
  split at hn
  next => simp at hn
  next hz =>
    cases Option.some.inj hn
    change DefinedAt u x.expression ∧ value u x.expression≠0 at hd
    simpa [expressionAt,hx] using hd.2

theorem run_instruction_node (p : List Instruction) (env : List Node)
    (hr : run [] p=some env) (i : Nat) (ins : Instruction) (hi : p[i]?=some ins) :
    ∃n, env[i]?=some n ∧ instruction env ins=some n := by
  have hl : env.length=p.length := by simpa using run_length [] p env hr
  have hlt : i<env.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp hi).choose
  have hins : instruction env ins=env[i]? := by
    simpa using run_instruction_layout [] p env hr i ins hi
  cases hn : env[i]? with
  | none => have hge := List.getElem?_eq_none_iff.mp hn; omega
  | some n => exact ⟨n,rfl,hins.trans hn⟩

theorem run_input_defined (u : Rat) (p : List Instruction) (env : List Node)
    (hr : run [] p=some env) (i : Nat) (ins : Instruction) (hi : p[i]?=some ins)
    (hd : DefinedAt u (expressionAt env i)) :
    ∀j, j∈inputs ins → DefinedAt u (expressionAt env j) := by
  obtain ⟨n,hn,hins⟩ := run_instruction_node p env hr i ins hi
  apply instruction_dependencies u env ins n hins
  simpa [expressionAt,hn] using hd

theorem run_inverse_nonzero (u : Rat) (p : List Instruction) (env : List Node)
    (hr : run [] p=some env) (i a : Nat) (hi : p[i]?=some (.inverse a))
    (hd : DefinedAt u (expressionAt env i)) :
    value u (expressionAt env a)≠0 := by
  obtain ⟨n,hn,hins⟩ := run_instruction_node p env hr i (.inverse a) hi
  apply instruction_inverse_nonzero u env a n hins
  simpa [expressionAt,hn] using hd

def propagate (p : List Instruction) (known : List Nat) (i : Nat) : List Nat :=
  if i∈known then
    match p[i]? with
    | none => known
    | some ins => inputs ins++known
  else known

def reached (p : List Instruction) (roots : List Nat) : List Nat :=
  (List.range p.length).reverse.foldl (propagate p) roots

def covers (p : List Instruction) (roots : List Nat) : Bool :=
  (List.range p.length).all (fun i => decide (i∈reached p roots))

def KnownDefined (u : Rat) (env : List Node) (known : List Nat) : Prop :=
  ∀i, i∈known → DefinedAt u (expressionAt env i)

theorem propagate_sound (u : Rat) (p : List Instruction) (env : List Node)
    (hr : run [] p=some env) (known : List Nat) (i : Nat)
    (hk : KnownDefined u env known) : KnownDefined u env (propagate p known i) := by
  unfold propagate
  split
  next hm =>
    cases hi : p[i]? with
    | none => simpa using hk
    | some ins =>
      intro j hj
      rcases List.mem_append.mp hj with hinput|hknown
      · exact run_input_defined u p env hr i ins hi (hk i hm) j hinput
      · exact hk j hknown
  next hm => exact hk

theorem propagate_fold_sound (u : Rat) (p : List Instruction) (env : List Node)
    (hr : run [] p=some env) (todo known : List Nat)
    (hk : KnownDefined u env known) :
    KnownDefined u env (todo.foldl (propagate p) known) := by
  induction todo generalizing known with
  | nil => exact hk
  | cons i is ih =>
    exact ih (propagate p known i) (propagate_sound u p env hr known i hk)

/-- Membership in the actually computed backward closure is sound even when
only a selected subset of registers is required by a downstream certificate. -/
theorem reached_sound (u : Rat) (p : List Instruction) (env : List Node)
    (hr : run [] p=some env) (roots : List Nat) (hd : KnownDefined u env roots) :
    KnownDefined u env (reached p roots) :=
  propagate_fold_sound u p env hr _ roots hd

/-- An executable finite coverage check, not a supplied semantic safety
promise, suffices to derive every ordinary register's definedness. -/
theorem covers_sound (u : Rat) (p : List Instruction) (env : List Node)
    (hr : run [] p=some env) (roots : List Nat) (hc : covers p roots=true)
    (hd : KnownDefined u env roots) :
    ∀i, i<p.length → DefinedAt u (expressionAt env i) := by
  intro i hi
  have hm : i∈reached p roots := of_decide_eq_true
    (List.all_eq_true.mp hc i (List.mem_range.mpr hi))
  exact reached_sound u p env hr roots hd i hm

end ConvexUnfolding.SectionC.MacroDependencyLayout
