module

public import ConvexUnfolding.Polyhedron.CircuitProgram

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Integer cross-multiplication certificates for the unchanged rational first-jet
interpreter. All divisions and arithmetic equalities are proved sound. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.RawCircuitTrace
open Lean.Grind
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)

structure Fraction where
  num : Int
  den : Int
  deriving Repr

def Fraction.value (a : Fraction) : Rat := Rat.divInt a.num a.den
def Fraction.Valid (a : Fraction) : Prop := a.den≠0
def Fraction.ofRat (a : Rat) : Fraction := ⟨a.num,a.den⟩
def Fraction.neg (a : Fraction) : Fraction := ⟨-a.num,a.den⟩
def Fraction.add (a b : Fraction) : Fraction := ⟨a.num*b.den+b.num*a.den,a.den*b.den⟩
def Fraction.mul (a b : Fraction) : Fraction := ⟨a.num*b.num,a.den*b.den⟩
def Fraction.inv (a : Fraction) : Fraction := ⟨a.den,a.num⟩

theorem ofRat_valid (a : Rat) : (Fraction.ofRat a).Valid := by
  change (a.den:Int)≠0
  exact Int.ofNat_ne_zero.mpr a.den_nz

theorem ofRat_value (a : Rat) : (Fraction.ofRat a).value=a := Rat.num_divInt_den a

theorem neg_valid (a : Fraction) (h : a.Valid) : a.neg.Valid := h
 theorem add_valid (a b : Fraction) (ha : a.Valid) (hb : b.Valid) : (a.add b).Valid := by
  exact Int.mul_ne_zero ha hb
 theorem mul_valid (a b : Fraction) (ha : a.Valid) (hb : b.Valid) : (a.mul b).Valid := add_valid a b ha hb
 theorem inv_valid (a : Fraction) (h : a.num≠0) : a.inv.Valid := h

theorem neg_value (a : Fraction) : a.neg.value= -a.value := (Rat.neg_divInt a.num a.den).symm
 theorem add_value (a b : Fraction) (ha : a.Valid) (hb : b.Valid) :
    (a.add b).value=a.value+b.value := (Rat.divInt_add_divInt a.num b.num ha hb).symm
 theorem mul_value (a b : Fraction) : (a.mul b).value=a.value*b.value :=
  (Rat.divInt_mul_divInt a.num b.num).symm
 theorem inv_value (a : Fraction) : a.inv.value=1/a.value := by
  unfold Fraction.inv Fraction.value
  rw [← Rat.inv_divInt]
  grind
 theorem value_nonzero (a : Fraction) (ha : a.Valid) (hn : a.num≠0) : a.value≠0 := by
  unfold Fraction.value
  rw [Rat.divInt_eq_div]
  have hd : (a.den:Rat)≠0 := by
    intro h
    apply ha
    exact Rat.intCast_eq_zero_iff.mp h
  have hn' : (a.num:Rat)≠0 := by simpa using hn
  grind

def checkFraction (a b : Fraction) : Bool :=
  decide (a.den≠0 ∧ b.den≠0 ∧ a.num*b.den=b.num*a.den)

theorem checkFraction_sound (a b : Fraction) (h : checkFraction a b=true) :
    a.Valid ∧ b.Valid ∧ a.value=b.value := by
  have h := _root_.of_decide_eq_true h
  exact ⟨h.1,h.2.1,(Rat.divInt_eq_divInt_iff h.1 h.2.1).mpr h.2.2⟩

structure RawJet where
  base : Fraction
  deriv : Fraction
  deriving Repr

def RawJet.value (a : RawJet) : Jet := ⟨a.base.value,a.deriv.value⟩
def RawJet.Valid (a : RawJet) : Prop := a.base.Valid ∧ a.deriv.Valid

def RawJet.constant (q : Rat) : RawJet := ⟨Fraction.ofRat q,⟨0,1⟩⟩
def RawJet.parameter : RawJet := ⟨⟨0,1⟩,⟨1,1⟩⟩
def RawJet.neg (a : RawJet) : RawJet := ⟨a.base.neg,a.deriv.neg⟩
def RawJet.add (a b : RawJet) : RawJet := ⟨a.base.add b.base,a.deriv.add b.deriv⟩
def RawJet.mul (a b : RawJet) : RawJet :=
  ⟨a.base.mul b.base,(a.deriv.mul b.base).add (a.base.mul b.deriv)⟩
def RawJet.inv (a : RawJet) : RawJet :=
  ⟨a.base.inv,a.deriv.neg.mul ((a.base.mul a.base).inv)⟩

theorem constant_valid (q : Rat) : (RawJet.constant q).Valid := ⟨ofRat_valid q,by change (1:Int)≠0; decide⟩
theorem parameter_valid : RawJet.parameter.Valid := by change (1:Int)≠0 ∧ (1:Int)≠0; decide
 theorem jet_neg_valid (a : RawJet) (ha : a.Valid) : a.neg.Valid := ⟨ha.1,ha.2⟩
 theorem jet_add_valid (a b : RawJet) (ha : a.Valid) (hb : b.Valid) : (a.add b).Valid :=
  ⟨add_valid _ _ ha.1 hb.1,add_valid _ _ ha.2 hb.2⟩
 theorem jet_mul_valid (a b : RawJet) (ha : a.Valid) (hb : b.Valid) : (a.mul b).Valid :=
  ⟨mul_valid _ _ ha.1 hb.1,add_valid _ _ (mul_valid _ _ ha.2 hb.1) (mul_valid _ _ ha.1 hb.2)⟩
 theorem jet_inv_valid (a : RawJet) (ha : a.Valid) (h : a.base.num≠0) : a.inv.Valid := by
  refine ⟨inv_valid _ h,mul_valid _ _ (neg_valid _ ha.2) (inv_valid _ ?_)⟩
  exact Int.mul_ne_zero h h

theorem constant_value (q : Rat) : (RawJet.constant q).value=Jet.constant q := by
  apply jet_ext
  · exact ofRat_value q
  · simp only [RawJet.constant,RawJet.value,Fraction.value,Jet.constant,Rat.zero_divInt]
 theorem parameter_value : RawJet.parameter.value=Jet.parameter := rfl
 theorem jet_neg_value (a : RawJet) : a.neg.value=a.value.neg := by
  apply jet_ext <;> exact neg_value _
 theorem jet_add_value (a b : RawJet) (ha : a.Valid) (hb : b.Valid) :
    (a.add b).value=a.value.add b.value := by
  apply jet_ext
  · exact add_value _ _ ha.1 hb.1
  · exact add_value _ _ ha.2 hb.2
 theorem jet_mul_value (a b : RawJet) (ha : a.Valid) (hb : b.Valid) :
    (a.mul b).value=a.value.mul b.value := by
  apply jet_ext
  · exact mul_value _ _
  · change ((a.deriv.mul b.base).add (a.base.mul b.deriv)).value=_
    rw [add_value _ _ (mul_valid _ _ ha.2 hb.1) (mul_valid _ _ ha.1 hb.2),mul_value,mul_value]
    rfl
 theorem jet_inv_value (a : RawJet) : a.inv.value=a.value.inv := by
  apply jet_ext
  · exact inv_value _
  · change (a.deriv.neg.mul (a.base.mul a.base).inv).value= -a.deriv.value/(a.base.value*a.base.value)
    rw [mul_value,neg_value,inv_value,mul_value]
    grind

def rawInstruction (env : List RawJet) : Instruction → Option RawJet
  | .constant q => some (RawJet.constant q)
  | .parameter => some RawJet.parameter
  | .negate a => do return (← env[a]?).neg
  | .add a b => do return (← env[a]?).add (← env[b]?)
  | .multiply a b => do return (← env[a]?).mul (← env[b]?)
  | .inverse a => do
      let x ← env[a]?
      if x.base.num=0 then none else some x.inv

theorem rawInstruction_sound (env : List RawJet) (i : Instruction) (r : RawJet)
    (he : ∀ a, a∈env → a.Valid) (hr : rawInstruction env i=some r) :
    r.Valid ∧ jetInstruction (env.map RawJet.value) i=some r.value := by
  cases i with
  | constant q => cases Option.some.inj hr; exact ⟨constant_valid q,by rw [constant_value]; rfl⟩
  | parameter => cases Option.some.inj hr; exact ⟨parameter_valid,by rw [parameter_value]; rfl⟩
  | negate i =>
    unfold rawInstruction at hr
    obtain ⟨a,ha,hr⟩ := Option.bind_eq_some_iff.mp hr
    cases Option.some.inj hr
    exact ⟨jet_neg_valid a (he a (List.mem_of_getElem? ha)),by
      simp [jetInstruction,List.getElem?_map,ha,jet_neg_value]⟩
  | add i j =>
    unfold rawInstruction at hr
    obtain ⟨a,ha,hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨b,hb,hr⟩ := Option.bind_eq_some_iff.mp hr
    cases Option.some.inj hr
    have hva := he a (List.mem_of_getElem? ha)
    have hvb := he b (List.mem_of_getElem? hb)
    exact ⟨jet_add_valid a b hva hvb,by
      simp [jetInstruction,List.getElem?_map,ha,hb,jet_add_value a b hva hvb]⟩
  | multiply i j =>
    unfold rawInstruction at hr
    obtain ⟨a,ha,hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨b,hb,hr⟩ := Option.bind_eq_some_iff.mp hr
    cases Option.some.inj hr
    have hva := he a (List.mem_of_getElem? ha)
    have hvb := he b (List.mem_of_getElem? hb)
    exact ⟨jet_mul_valid a b hva hvb,by
      simp [jetInstruction,List.getElem?_map,ha,hb,jet_mul_value a b hva hvb]⟩
  | inverse i =>
    unfold rawInstruction at hr
    obtain ⟨a,ha,hr⟩ := Option.bind_eq_some_iff.mp hr
    split at hr
    next => simp at hr
    next hn =>
      cases Option.some.inj hr
      have hva := he a (List.mem_of_getElem? ha)
      have hnz := value_nonzero a.base hva.1 hn
      exact ⟨jet_inv_valid a hva hn,by
        rw [jet_inv_value]
        simp [jetInstruction,List.getElem?_map,ha,RawJet.value,hnz]⟩

def checkJet (a b : RawJet) : Bool := checkFraction a.base b.base && checkFraction a.deriv b.deriv

theorem checkJet_sound (a b : RawJet) (h : checkJet a b=true) : b.Valid ∧ a.value=b.value := by
  have h := Bool.and_eq_true_iff.mp h
  have hb := checkFraction_sound a.base b.base h.1
  have hd := checkFraction_sound a.deriv b.deriv h.2
  exact ⟨⟨hb.2.1,hd.2.1⟩,jet_ext _ _ hb.2.2 hd.2.2⟩

def checkRawTrace : List RawJet → List Instruction → List RawJet → Bool
  | _,[],[] => true
  | env,i::is,t::ts => match rawInstruction env i with
      | none => false
      | some r => if checkJet r t then checkRawTrace (env++[t]) is ts else false
  | _,_,_ => false

/-- All certificate arithmetic is integer arithmetic. Soundness returns the
original exact Rat interpreter, with the same instruction list and trace. -/
theorem rawTrace_sound (env : List RawJet) (p : List Instruction) (trace : List RawJet)
    (he : ∀ a, a∈env → a.Valid) (ht : checkRawTrace env p trace=true) :
    jetRun (env.map RawJet.value) p=some ((env++trace).map RawJet.value) := by
  induction p generalizing env trace with
  | nil => cases trace <;> simp [checkRawTrace] at ht ⊢; rfl
  | cons i is ih =>
    cases trace with
    | nil => simp [checkRawTrace] at ht
    | cons t ts =>
      unfold checkRawTrace at ht
      cases hr : rawInstruction env i with
      | none => simp [hr] at ht
      | some r =>
        simp only [hr] at ht
        split at ht
        next hcheck =>
          have hc := checkJet_sound r t hcheck
          have hir := (rawInstruction_sound env i r he hr).2
          rw [hc.2] at hir
          have hnext : ∀ a, a∈env++[t] → a.Valid := by
            intro a ha
            simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
            rcases ha with ha | rfl
            · exact he a ha
            · exact hc.1
          have hind := ih (env++[t]) ts hnext ht
          simpa [jetRun,hir,List.map_append,List.map_cons,List.map_nil,List.append_assoc] using hind
        next => simp at ht

end ConvexUnfolding.SectionC.RawCircuitTrace
