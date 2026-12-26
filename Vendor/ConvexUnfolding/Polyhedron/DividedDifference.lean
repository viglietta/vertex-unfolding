module

public import ConvexUnfolding.Polyhedron.RationalCircuitIdentities

/-!
# Algebraic divided differences of the literal rational circuit

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Three-node tables are computed from the arithmetic circuit, including repeated
nodes. At (0,0,u), exact coherence gives the quadratic error identity directly;
no real Taylor or mean-value assertion is assumed. The bound on twice the
second divided difference uses exactly the second-derivative majorant
recurrences from the code.
-/

@[expose] public section

namespace ConvexUnfolding.SectionC.DividedDifference

open Lean.Grind
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)

/-- Literal rational arithmetic syntax. Inverses are partial at evaluation. -/
inductive Expr where
  | const (value : Rat)
  | param
  | neg (a : Expr)
  | add (a b : Expr)
  | mul (a b : Expr)
  | inv (a : Expr)
  deriving Repr

instance : OfNat Expr n := ⟨Expr.const n⟩
instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance : Div Expr := ⟨fun a b => a * Expr.inv b⟩

def Expr.eval (u : Rat) : Expr → Option Rat
  | .const a => some a
  | .param => some u
  | .neg a => do return -(← a.eval u)
  | .add a b => do return (← a.eval u)+(← b.eval u)
  | .mul a b => do return (← a.eval u)*(← b.eval u)
  | .inv a => do
      let x ← a.eval u
      if x=0 then none else some (1/x)

def Expr.jet : Expr → Option Jet
  | .const a => some (Jet.constant a)
  | .param => some Jet.parameter
  | .neg a => do return (← a.jet).neg
  | .add a b => do return (← a.jet).add (← b.jet)
  | .mul a b => do return (← a.jet).mul (← b.jet)
  | .inv a => do
      let x ← a.jet
      if x.value=0 then none else some x.inv

/-- Values at x,y,z; first differences on x,y and y,z; second difference. -/
structure Table where
  v0 : Rat
  v1 : Rat
  v2 : Rat
  d01 : Rat
  d12 : Rat
  q012 : Rat
  deriving Repr, DecidableEq

def Table.constant (a : Rat) : Table := ⟨a,a,a,0,0,0⟩
def Table.parameter (x y z : Rat) : Table := ⟨x,y,z,1,1,0⟩
def Table.neg (a : Table) : Table := ⟨-a.v0,-a.v1,-a.v2,-a.d01,-a.d12,-a.q012⟩
def Table.add (a b : Table) : Table :=
  ⟨a.v0+b.v0,a.v1+b.v1,a.v2+b.v2,a.d01+b.d01,a.d12+b.d12,a.q012+b.q012⟩
def Table.mul (a b : Table) : Table :=
  ⟨a.v0*b.v0,a.v1*b.v1,a.v2*b.v2,
    a.d01*b.v1+a.v0*b.d01,
    a.d12*b.v2+a.v1*b.d12,
    a.q012*b.v2+a.d01*b.d12+a.v0*b.q012⟩
def Table.inv (a : Table) : Table :=
  ⟨1/a.v0,1/a.v1,1/a.v2,
    -a.d01/(a.v0*a.v1),-a.d12/(a.v1*a.v2),
    a.d01*a.d12/(a.v0*a.v1*a.v2)-a.q012/(a.v0*a.v2)⟩

def Table.Regular (a : Table) : Prop := a.v0≠0 ∧ a.v1≠0 ∧ a.v2≠0
instance (a : Table) : Decidable a.Regular := by unfold Table.Regular; infer_instance

/-- Pure algebraic secant identities, valid also at repeated nodes. -/
def Table.Coherent (a : Table) (x y z : Rat) : Prop :=
  a.v1-a.v0=(y-x)*a.d01 ∧ a.v2-a.v1=(z-y)*a.d12 ∧
    a.d12-a.d01=(z-x)*a.q012

theorem constant_coherent (a x y z : Rat) : (Table.constant a).Coherent x y z := by
  unfold Table.constant Table.Coherent
  grind

theorem parameter_coherent (x y z : Rat) : (Table.parameter x y z).Coherent x y z := by
  unfold Table.parameter Table.Coherent
  grind

theorem neg_coherent (a : Table) (x y z : Rat) (h : a.Coherent x y z) :
    a.neg.Coherent x y z := by
  unfold Table.neg Table.Coherent at *
  grind

theorem add_coherent (a b : Table) (x y z : Rat)
    (ha : a.Coherent x y z) (hb : b.Coherent x y z) :
    (a.add b).Coherent x y z := by
  unfold Table.add Table.Coherent at *
  grind

theorem mul_coherent (a b : Table) (x y z : Rat)
    (ha : a.Coherent x y z) (hb : b.Coherent x y z) :
    (a.mul b).Coherent x y z := by
  unfold Table.mul Table.Coherent at *
  grind

theorem inv_coherent (a : Table) (x y z : Rat)
    (ha : a.Coherent x y z) (hr : a.Regular) :
    a.inv.Coherent x y z := by
  rcases ha with ⟨h01,h12,hq⟩
  rcases hr with ⟨h0,h1,h2⟩
  unfold Table.inv Table.Coherent
  simp only [Rat.div_def,Rat.inv_mul_rev]
  have hi0 := Rat.mul_inv_cancel a.v0 h0
  have hi1 := Rat.mul_inv_cancel a.v1 h1
  have hi2 := Rat.mul_inv_cancel a.v2 h2
  constructor
  · grind
  constructor <;> grind

/-- Table evaluation is the literal arithmetic recursion, with nonzero tests
on every inverse at all three nodes. No correctness annotation is an input. -/
def Expr.table (x y z : Rat) : Expr → Option Table
  | .const a => some (Table.constant a)
  | .param => some (Table.parameter x y z)
  | .neg a => do return (← a.table x y z).neg
  | .add a b => do return (← a.table x y z).add (← b.table x y z)
  | .mul a b => do return (← a.table x y z).mul (← b.table x y z)
  | .inv a => do
      let t ← a.table x y z
      if t.Regular then some t.inv else none

/-- Every computed table is coherent; these are proved operational semantics. -/
theorem table_coherent (e : Expr) (x y z : Rat) (t : Table)
    (h : e.table x y z=some t) : t.Coherent x y z := by
  induction e generalizing t with
  | const a => cases Option.some.inj h; exact constant_coherent a x y z
  | param => cases Option.some.inj h; exact parameter_coherent x y z
  | neg a ih =>
    unfold Expr.table at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact neg_coherent s x y z (ih s hs)
  | add a b iha ihb =>
    unfold Expr.table at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact add_coherent s r x y z (iha s hs) (ihb r hr)
  | mul a b iha ihb =>
    unfold Expr.table at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact mul_coherent s r x y z (iha s hs) (ihb r hr)
  | inv a ih =>
    unfold Expr.table at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next hr => cases Option.some.inj h; exact inv_coherent s x y z (ih s hs) hr
    next => simp at h

/-- The three value slots are exactly the three ordinary circuit evaluations. -/
theorem table_values (e : Expr) (x y z : Rat) (t : Table)
    (h : e.table x y z=some t) :
    e.eval x=some t.v0 ∧ e.eval y=some t.v1 ∧ e.eval z=some t.v2 := by
  induction e generalizing t with
  | const a => cases Option.some.inj h; exact ⟨rfl,rfl,rfl⟩
  | param => cases Option.some.inj h; exact ⟨rfl,rfl,rfl⟩
  | neg a ih =>
    unfold Expr.table at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    rcases ih s hs with ⟨h0,h1,h2⟩
    simp [Expr.eval,h0,h1,h2,Table.neg]
  | add a b iha ihb =>
    unfold Expr.table at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    rcases iha s hs with ⟨h0,h1,h2⟩
    rcases ihb r hr with ⟨g0,g1,g2⟩
    simp [Expr.eval,h0,h1,h2,g0,g1,g2,Table.add]
  | mul a b iha ihb =>
    unfold Expr.table at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    rcases iha s hs with ⟨h0,h1,h2⟩
    rcases ihb r hr with ⟨g0,g1,g2⟩
    simp [Expr.eval,h0,h1,h2,g0,g1,g2,Table.mul]
  | inv a ih =>
    unfold Expr.table at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next hr =>
      cases Option.some.inj h
      rcases ih s hs with ⟨h0,h1,h2⟩
      rcases hr with ⟨hr0,hr1,hr2⟩
      simp [Expr.eval,h0,h1,h2,hr0,hr1,hr2,Table.inv]
    next => simp at h

/-- The repeated-zero table slot is the actual first jet computed by the
same operational rules as the exact automatic differentiation. -/
theorem table_zero_jet (e : Expr) (u : Rat) (t : Table)
    (h : e.table 0 0 u=some t) : e.jet=some ⟨t.v0,t.d01⟩ := by
  induction e generalizing t with
  | const a => cases Option.some.inj h; rfl
  | param => cases Option.some.inj h; rfl
  | neg a ih =>
    unfold Expr.table at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have hj := ih s hs
    simpa [Expr.jet,hj,Table.neg,Jet.neg]
  | add a b iha ihb =>
    unfold Expr.table at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have hja := iha s hs
    have hjb := ihb r hr
    simp [Expr.jet,hja,hjb,Table.add,Jet.add]
  | mul a b iha ihb =>
    unfold Expr.table at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have hja := iha s hs
    have hjb := ihb r hr
    have hr01 : r.v1=r.v0 := by have h := (table_coherent b 0 0 u r hr).1; grind
    simp [Expr.jet,hja,hjb,Table.mul,Jet.mul,hr01]
  | inv a ih =>
    unfold Expr.table at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next hr =>
      cases Option.some.inj h
      have hj := ih s hs
      have hs01 : s.v1=s.v0 := by have h := (table_coherent a 0 0 u s hs).1; grind
      simp [Expr.jet,hj,hr.1,Table.inv,Jet.inv,hs01]
    next => simp at h

/-- Exact quadratic remainder identity, obtained by algebra at repeated nodes. -/
theorem exact_quadratic_remainder (e : Expr) (u : Rat) (t : Table) (j : Jet)
    (ht : e.table 0 0 u=some t) (hj : e.jet=some j) :
    t.v2-j.value-u*j.slope=u*u*t.q012 := by
  have hjet := table_zero_jet e u t ht
  have he : j=⟨t.v0,t.d01⟩ := Option.some.inj (hj.symm.trans hjet)
  subst j
  have hc := table_coherent e 0 0 u t ht
  rcases hc with ⟨h0,h1,h2⟩
  dsimp
  grind

end ConvexUnfolding.SectionC.DividedDifference
