module

public import ConvexUnfolding.Polyhedron.Seed.MacroDependencyLayout
public import ConvexUnfolding.Polyhedron.Source.SourcePlaneJets
public import ConvexUnfolding.Polyhedron.Source.SourcePlacement

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Exact expression-level adapter from the actual macro roots to the constant
source-fan roots. The macro's parameter-times-zero scaffolding is retained;
only semantics and first jets, not syntactic equality, are identified. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceRootAdapter
open Lean.Grind
open CircuitProgram MacroCircuitLift MacroDependencyLayout DividedDifference ExprSafety
  PointwiseEvaluation SourcePlaneJets SourceFanGeometry SourcePlacement
open ConvexUnfolding.SectionB.RationalCircuitIdentities

def expressionInstruction (E : Nat → Expr) : Instruction → Expr
  | .constant q => .const q
  | .parameter => .param
  | .negate a => .neg (E a)
  | .add a b => .add (E a) (E b)
  | .multiply a b => .mul (E a) (E b)
  | .inverse a => .inv (E a)

theorem instruction_expression (env : List Node) (ins : Instruction) (n : Node)
    (hi : instruction env ins=some n) :
    n.expression=expressionInstruction (expressionAt env) ins := by
  cases ins with
  | constant q => cases Option.some.inj hi; rfl
  | parameter => cases Option.some.inj hi; rfl
  | negate a =>
    unfold instruction at hi
    obtain ⟨x,hx,hn⟩ := Option.bind_eq_some_iff.mp hi
    cases Option.some.inj hn
    simp [expressionInstruction,expressionAt,hx]
  | add a b =>
    unfold instruction at hi
    obtain ⟨x,hx,ht⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨y,hy,hn⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj hn
    simp [expressionInstruction,expressionAt,hx,hy]
  | multiply a b =>
    unfold instruction at hi
    obtain ⟨x,hx,ht⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨y,hy,hn⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj hn
    simp [expressionInstruction,expressionAt,hx,hy]
  | inverse a =>
    unfold instruction at hi
    obtain ⟨x,hx,hn⟩ := Option.bind_eq_some_iff.mp hi
    split at hn
    next => simp at hn
    next hz =>
      cases Option.some.inj hn
      simp [expressionInstruction,expressionAt,hx]

/-- Actual execution fixes each complete AST against the final register
environment. No ordinary-parameter division premise is needed for this lemma. -/
theorem run_expression_layout (p : List Instruction) (env : List Node)
    (hr : run [] p=some env) :
    ∀i ins, p[i]?=some ins → expressionAt env i=expressionInstruction (expressionAt env) ins := by
  intro i ins hi
  have hl : env.length=p.length := by simpa using run_length [] p env hr
  have hlt : i<env.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp hi).choose
  have hins : instruction env ins=env[i]? := by
    simpa using run_instruction_layout [] p env hr i ins hi
  cases hn : env[i]? with
  | none => have hge := List.getElem?_eq_none_iff.mp hn; omega
  | some n =>
    rw [hn] at hins
    simpa [expressionAt,hn] using instruction_expression env ins n hins

def scaffold : Expr := .mul .param (.const 0)
def padded (q : Rat) : Expr := .add scaffold (.const q)
def literalRoot0 : E3 := ⟨padded 0,padded 0,scaffold⟩
def literalRoot1 : E3 := ⟨padded 1,padded 0,scaffold⟩
def literalRoot2 : E3 := ⟨padded (1/2),padded rootY,scaffold⟩
def literalNormal0 : E3 := ⟨scaffold,scaffold,padded 1⟩
def constantNormal0 : E3 := ⟨0,0,1⟩

def macroRoot0 (env : List Node) : E3 := (points env)[0]?.getD zeroPoint
def macroRoot1 (env : List Node) : E3 := (points env)[1]?.getD zeroPoint
def macroRoot2 (env : List Node) : E3 := (points env)[2]?.getD zeroPoint
def macroNormal0 (env : List Node) : E3 := (normals env)[0]?.getD zeroPoint

theorem macroRoot0_registers (env : List Node) : macroRoot0 env=expression3 env (3,5,6) := rfl
theorem macroRoot1_registers (env : List Node) : macroRoot1 env=expression3 env (9,11,12) := rfl
theorem macroRoot2_registers (env : List Node) : macroRoot2 env=expression3 env (15,18,19) := rfl
theorem macroNormal0_registers (env : List Node) : macroNormal0 env=expression3 env (20,21,23) := rfl

theorem literal_rootY :
    (664613997892457936451903530140172289:Rat)/1329227995784915872903807060280344576=rootY := by
  unfold rootY delta
  decide +kernel

/-- Only the actual first twenty-four program instructions are used. Their
literal lookups are checked by reduction, and all AST equations follow from
the generic successful-execution theorem. -/
theorem macro_root_shapes (env : List Node) (hr : run [] MacroCircuitData.program=some env) :
    macroRoot0 env=literalRoot0 ∧ macroRoot1 env=literalRoot1 ∧
      macroRoot2 env=literalRoot2 ∧ macroNormal0 env=literalNormal0 := by
  have h := run_expression_layout MacroCircuitData.program env hr
  have h0 : expressionAt env 0=Expr.param := h 0 .parameter (by rfl)
  have h1 : expressionAt env 1=Expr.const 0 := h 1 (.constant 0) (by rfl)
  have h2 : expressionAt env 2=scaffold := by
    simpa only [expressionInstruction,scaffold,padded,h0,h1] using h 2 (.multiply 0 1) (by rfl)
  have h3 : expressionAt env 3=padded 0 := by
    simpa only [expressionInstruction,scaffold,padded,h2,h1] using h 3 (.add 2 1) (by rfl)
  have h4 : expressionAt env 4=scaffold := by
    simpa only [expressionInstruction,scaffold,padded,h0,h1] using h 4 (.multiply 0 1) (by rfl)
  have h5 : expressionAt env 5=padded 0 := by
    simpa only [expressionInstruction,scaffold,padded,h4,h1] using h 5 (.add 4 1) (by rfl)
  have h6 : expressionAt env 6=scaffold := by
    simpa only [expressionInstruction,scaffold,padded,h0,h1] using h 6 (.multiply 0 1) (by rfl)
  have h7 : expressionAt env 7=scaffold := by
    simpa only [expressionInstruction,scaffold,padded,h0,h1] using h 7 (.multiply 0 1) (by rfl)
  have h8 : expressionAt env 8=Expr.const 1 := h 8 (.constant 1) (by rfl)
  have h9 : expressionAt env 9=padded 1 := by
    simpa only [expressionInstruction,scaffold,padded,h7,h8] using h 9 (.add 7 8) (by rfl)
  have h10 : expressionAt env 10=scaffold := by
    simpa only [expressionInstruction,scaffold,padded,h0,h1] using h 10 (.multiply 0 1) (by rfl)
  have h11 : expressionAt env 11=padded 0 := by
    simpa only [expressionInstruction,scaffold,padded,h10,h1] using h 11 (.add 10 1) (by rfl)
  have h12 : expressionAt env 12=scaffold := by
    simpa only [expressionInstruction,scaffold,padded,h0,h1] using h 12 (.multiply 0 1) (by rfl)
  have h13 : expressionAt env 13=scaffold := by
    simpa only [expressionInstruction,scaffold,padded,h0,h1] using h 13 (.multiply 0 1) (by rfl)
  have h14 : expressionAt env 14=Expr.const (1/2) := h 14 (.constant (1/2)) (by rfl)
  have h15 : expressionAt env 15=padded (1/2) := by
    simpa only [expressionInstruction,scaffold,padded,h13,h14] using h 15 (.add 13 14) (by rfl)
  have h16 : expressionAt env 16=scaffold := by
    simpa only [expressionInstruction,scaffold,padded,h0,h1] using h 16 (.multiply 0 1) (by rfl)
  have h17 : expressionAt env 17=Expr.const rootY := by
    have hh := h 17 (.constant (664613997892457936451903530140172289 /
      1329227995784915872903807060280344576)) (by rfl)
    simpa only [expressionInstruction,literal_rootY] using hh
  have h18 : expressionAt env 18=padded rootY := by
    simpa only [expressionInstruction,scaffold,padded,h16,h17] using h 18 (.add 16 17) (by rfl)
  have h19 : expressionAt env 19=scaffold := by
    simpa only [expressionInstruction,scaffold,padded,h0,h1] using h 19 (.multiply 0 1) (by rfl)
  have h20 : expressionAt env 20=scaffold := by
    simpa only [expressionInstruction,scaffold,padded,h0,h1] using h 20 (.multiply 0 1) (by rfl)
  have h21 : expressionAt env 21=scaffold := by
    simpa only [expressionInstruction,scaffold,padded,h0,h1] using h 21 (.multiply 0 1) (by rfl)
  have h22 : expressionAt env 22=scaffold := by
    simpa only [expressionInstruction,scaffold,padded,h0,h1] using h 22 (.multiply 0 1) (by rfl)
  have h23 : expressionAt env 23=padded 1 := by
    simpa only [expressionInstruction,scaffold,padded,h22,h8] using h 23 (.add 22 8) (by rfl)
  rw [macroRoot0_registers,macroRoot1_registers,macroRoot2_registers,macroNormal0_registers]
  simp only [expression3,h3,h5,h6,h9,h11,h12,h15,h18,h19,h20,h21,h23,
    literalRoot0,literalRoot1,literalRoot2,literalNormal0,and_self]

theorem scaffold_defined (u : Rat) : DefinedAt u scaffold := ⟨True.intro,True.intro⟩
theorem scaffold_safe : Safe scaffold := ⟨True.intro,True.intro⟩

theorem scaffold_value (u : Rat) : value u scaffold=0 := by
  simp only [scaffold,value,Rat.mul_zero]

theorem scaffold_jet : totalJet scaffold=Jet.constant 0 := by
  apply CircuitProgram.jet_ext <;>
    simp only [scaffold,totalJet,Jet.mul,Jet.constant,Jet.parameter] <;> grind

theorem scaffold_add_jet (q : Rat) : totalJet (padded q)=Jet.constant q := by
  apply CircuitProgram.jet_ext <;>
    simp only [padded,totalJet,scaffold_jet,Jet.add,Jet.constant] <;> grind

theorem literal_roots_defined (u : Rat) :
    literalRoot0.DefinedAt u ∧ literalRoot1.DefinedAt u ∧
      literalRoot2.DefinedAt u ∧ literalNormal0.DefinedAt u := by
  simp only [E3.DefinedAt,literalRoot0,literalRoot1,literalRoot2,literalNormal0,
    padded,scaffold_defined,DefinedAt,and_self]

theorem literal_roots_safe :
    literalRoot0.Safe ∧ literalRoot1.Safe ∧ literalRoot2.Safe ∧ literalNormal0.Safe := by
  simp only [E3.Safe,literalRoot0,literalRoot1,literalRoot2,literalNormal0,
    padded,scaffold,Safe,and_self]

theorem literal_roots_value (u : Rat) :
    literalRoot0.value u=root0.value u ∧ literalRoot1.value u=root1.value u ∧
      literalRoot2.value u=(flatRoot rootY).value u ∧ literalNormal0.value u=constantNormal0.value u := by
  simp only [literalRoot0,literalRoot1,literalRoot2,literalNormal0,root0,root1,flatRoot,
    constantNormal0,E3.value,padded,value,scaffold, value_zero,value_one,Rat.mul_zero,Rat.zero_add,and_self]

theorem literal_roots_jet :
    literalRoot0.jet=root0.jet ∧ literalRoot1.jet=root1.jet ∧
      literalRoot2.jet=(flatRoot rootY).jet ∧ literalNormal0.jet=constantNormal0.jet := by
  simp only [literalRoot0,literalRoot1,literalRoot2,literalNormal0,root0,root1,flatRoot,
    constantNormal0,E3.jet,scaffold_add_jet,scaffold_jet,total_const,total_zero,total_one,and_self]

theorem macro_roots_defined (env : List Node) (hr : run [] MacroCircuitData.program=some env) (u : Rat) :
    (macroRoot0 env).DefinedAt u ∧ (macroRoot1 env).DefinedAt u ∧
      (macroRoot2 env).DefinedAt u ∧ (macroNormal0 env).DefinedAt u := by
  have h := macro_root_shapes env hr
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact literal_roots_defined u

theorem macro_roots_safe (env : List Node) (hr : run [] MacroCircuitData.program=some env) :
    (macroRoot0 env).Safe ∧ (macroRoot1 env).Safe ∧ (macroRoot2 env).Safe ∧ (macroNormal0 env).Safe := by
  have h := macro_root_shapes env hr
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact literal_roots_safe

theorem macro_roots_value (env : List Node) (hr : run [] MacroCircuitData.program=some env) (u : Rat) :
    (macroRoot0 env).value u=root0.value u ∧ (macroRoot1 env).value u=root1.value u ∧
      (macroRoot2 env).value u=(flatRoot rootY).value u ∧
      (macroNormal0 env).value u=constantNormal0.value u := by
  have h := macro_root_shapes env hr
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact literal_roots_value u

theorem macro_roots_jet (env : List Node) (hr : run [] MacroCircuitData.program=some env) :
    (macroRoot0 env).jet=root0.jet ∧ (macroRoot1 env).jet=root1.jet ∧
      (macroRoot2 env).jet=(flatRoot rootY).jet ∧ (macroNormal0 env).jet=constantNormal0.jet := by
  have h := macro_root_shapes env hr
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact literal_roots_jet

end ConvexUnfolding.SectionC.SourceRootAdapter
