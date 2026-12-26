module

public import ConvexUnfolding.Polyhedron.CircuitProgram
public import ConvexUnfolding.Polyhedron.StellarHistoryJet

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Structural zero-reference safety of literal expressions and annotation existence. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.ExprSafety
open Lean.Grind
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)
open ConvexUnfolding.SectionB.StellarBirthJet (J3)

/-- Total dual-number arithmetic is used only to express the structural checks. -/
def totalJet : Expr → Jet
  | .const q => Jet.constant q
  | .param => Jet.parameter
  | .neg e => (totalJet e).neg
  | .add e f => (totalJet e).add (totalJet f)
  | .mul e f => (totalJet e).mul (totalJet f)
  | .inv e => (totalJet e).inv

theorem total_const (q : Rat) : totalJet (.const q)=Jet.constant q := rfl
theorem total_param : totalJet Expr.param=Jet.parameter := rfl
theorem total_nat (k : Nat) : totalJet (OfNat.ofNat k:Expr)=Jet.constant (k:Rat) := rfl
theorem total_neg (e : Expr) : totalJet (-e)=(totalJet e).neg := rfl
theorem total_add (e f : Expr) : totalJet (e+f)=(totalJet e).add (totalJet f) := rfl
theorem total_mul (e f : Expr) : totalJet (e*f)=(totalJet e).mul (totalJet f) := rfl
theorem total_sub (e f : Expr) : totalJet (e-f)=(totalJet e).add (totalJet f).neg := rfl
theorem total_div (e f : Expr) : totalJet (e/f)=(totalJet e).div (totalJet f) := rfl

theorem total_zero : totalJet (0:Expr)=Jet.constant 0 := rfl
theorem total_one : totalJet (1:Expr)=Jet.constant 1 := rfl
theorem total_two : totalJet (2:Expr)=Jet.constant 2 := rfl
theorem total_four : totalJet (4:Expr)=Jet.constant 4 := rfl

/-- Every inverse of the actual expression is checked at its actual reference. -/
def Safe : Expr → Prop
  | .const _ => True
  | .param => True
  | .neg e => Safe e
  | .add e f => Safe e ∧ Safe f
  | .mul e f => Safe e ∧ Safe f
  | .inv e => Safe e ∧ (totalJet e).value≠0

theorem safe_jet (e : Expr) (hs : Safe e) : e.jet=some (totalJet e) := by
  induction e with
  | const q => rfl
  | param => rfl
  | neg e ih => simp [Expr.jet,totalJet,ih hs]
  | add e f ihe ihf => simp [Expr.jet,totalJet,ihe hs.1,ihf hs.2]
  | mul e f ihe ihf => simp [Expr.jet,totalJet,ihe hs.1,ihf hs.2]
  | inv e ih => simp [Expr.jet,totalJet,ih hs.1,hs.2]

theorem jet_safe (e : Expr) (j : Jet) (hj : e.jet=some j) : Safe e ∧ totalJet e=j := by
  induction e generalizing j with
  | const q => cases Option.some.inj hj; exact ⟨True.intro,rfl⟩
  | param => cases Option.some.inj hj; exact ⟨True.intro,rfl⟩
  | neg e ih =>
    unfold Expr.jet at hj
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hj
    cases Option.some.inj he
    obtain ⟨hs,ht⟩ := ih a ha
    exact ⟨hs,by simp [totalJet,ht]⟩
  | add e f ihe ihf =>
    unfold Expr.jet at hj
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp he
    cases Option.some.inj he
    obtain ⟨hs,ht⟩ := ihe a ha
    obtain ⟨hfs,hft⟩ := ihf b hb
    exact ⟨⟨hs,hfs⟩,by simp [totalJet,ht,hft]⟩
  | mul e f ihe ihf =>
    unfold Expr.jet at hj
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp he
    cases Option.some.inj he
    obtain ⟨hs,ht⟩ := ihe a ha
    obtain ⟨hfs,hft⟩ := ihf b hb
    exact ⟨⟨hs,hfs⟩,by simp [totalJet,ht,hft]⟩
  | inv e ih =>
    unfold Expr.jet at hj
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hj
    split at he
    next => simp at he
    next hz =>
      cases Option.some.inj he
      obtain ⟨hs,ht⟩ := ih a ha
      exact ⟨⟨hs,by rw [ht]; exact hz⟩,by simp [totalJet,ht]⟩

theorem safe_annotation (e : Expr) (hs : Safe e) :
    ∃ a, annotate e=some a ∧ a.jet=totalJet e := by
  induction e with
  | const q => exact ⟨_,rfl,rfl⟩
  | param => exact ⟨_,rfl,rfl⟩
  | neg e ih =>
    obtain ⟨a,ha,hj⟩ := ih hs
    exact ⟨a.neg,by simp [annotate,ha],by simp [Annotation.neg,totalJet,hj]⟩
  | add e f ihe ihf =>
    obtain ⟨a,ha,hj⟩ := ihe hs.1
    obtain ⟨b,hb,hbj⟩ := ihf hs.2
    exact ⟨a.add b,by simp [annotate,ha,hb],by simp [Annotation.add,totalJet,hj,hbj]⟩
  | mul e f ihe ihf =>
    obtain ⟨a,ha,hj⟩ := ihe hs.1
    obtain ⟨b,hb,hbj⟩ := ihf hs.2
    exact ⟨a.mul b,by simp [annotate,ha,hb],by simp [Annotation.mul,totalJet,hj,hbj]⟩
  | inv e ih =>
    obtain ⟨a,ha,hj⟩ := ih hs.1
    exact ⟨a.inv,by simp [annotate,ha,hj,hs.2],by simp [Annotation.inv,totalJet,hj]⟩

theorem safe_const (q : Rat) : Safe (.const q) := True.intro
theorem safe_param : Safe Expr.param := True.intro
theorem safe_neg (e : Expr) (h : Safe e) : Safe (-e) := h
theorem safe_add (e f : Expr) (he : Safe e) (hf : Safe f) : Safe (e+f) := ⟨he,hf⟩
theorem safe_sub (e f : Expr) (he : Safe e) (hf : Safe f) : Safe (e-f) := ⟨he,hf⟩
theorem safe_mul (e f : Expr) (he : Safe e) (hf : Safe f) : Safe (e*f) := ⟨he,hf⟩
theorem safe_div (e f : Expr) (he : Safe e) (hf : Safe f) (h0 : (totalJet f).value≠0) :
    Safe (e/f) := ⟨he,⟨hf,h0⟩⟩

structure E3 where
  x : Expr
  y : Expr
  z : Expr
  deriving Repr

def E3.jet (p : E3) : J3 := ⟨totalJet p.x,totalJet p.y,totalJet p.z⟩
def E3.Safe (p : E3) : Prop := ExprSafety.Safe p.x ∧ ExprSafety.Safe p.y ∧ ExprSafety.Safe p.z

def E3.sub (p q : E3) : E3 := ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩

theorem E3.sub_safe (p q : E3) (hp : p.Safe) (hq : q.Safe) : (p.sub q).Safe :=
  ⟨safe_sub _ _ hp.1 hq.1,safe_sub _ _ hp.2.1 hq.2.1,safe_sub _ _ hp.2.2 hq.2.2⟩

theorem E3.sub_jet (p q : E3) :
    (p.sub q).jet=ConvexUnfolding.SectionB.StellarBirthJet.difference p.jet q.jet := rfl

theorem jet_mul_assoc (a b c : Jet) : (a.mul b).mul c=a.mul (b.mul c) := by
  apply CircuitProgram.jet_ext <;> unfold Jet.mul <;> grind

theorem jet_add_assoc (a b c : Jet) : (a.add b).add c=a.add (b.add c) := by
  apply CircuitProgram.jet_ext <;> unfold Jet.add <;> grind

theorem jet_constant_mul (a b : Rat) : (Jet.constant a).mul (Jet.constant b)=Jet.constant (a*b) := by
  apply CircuitProgram.jet_ext <;> unfold Jet.mul Jet.constant <;> grind

theorem jet_constant_factor (a b : Rat) (c : Jet) :
    (Jet.constant a).mul ((Jet.constant b).mul c)=(Jet.constant (a*b)).mul c := by
  rw [← jet_mul_assoc,jet_constant_mul]

theorem jet_add_zero (a : Jet) : a.add (Jet.constant 0)=a := by
  apply CircuitProgram.jet_ext <;> unfold Jet.add Jet.constant <;> grind

theorem jet_zero_add (a : Jet) : (Jet.constant 0).add a=a := by
  apply CircuitProgram.jet_ext <;> unfold Jet.add Jet.constant <;> grind

theorem jet_neg_sub (a b : Jet) : (a.add b.neg).neg=b.add a.neg := by
  apply CircuitProgram.jet_ext <;> unfold Jet.neg Jet.add <;> grind

theorem jet_mul_neg (a b : Jet) : a.mul b.neg=(a.mul b).neg := by
  apply CircuitProgram.jet_ext <;> unfold Jet.mul Jet.neg <;> grind


theorem jet_neg_mul (a b : Jet) : (a.mul b).neg=a.mul b.neg := (jet_mul_neg a b).symm

theorem jet_one_mul (a : Jet) : (Jet.constant 1).mul a=a := by
  apply CircuitProgram.jet_ext <;> unfold Jet.mul Jet.constant <;> grind

theorem jet_mul_one (a : Jet) : a.mul (Jet.constant 1)=a := by
  apply CircuitProgram.jet_ext <;> unfold Jet.mul Jet.constant <;> grind

end ConvexUnfolding.SectionC.ExprSafety
