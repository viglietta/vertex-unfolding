module

public import ConvexUnfolding.Polyhedron.AnalyticCircuit

/-!
# Finite coordinate/sign transfer for literal rational circuits

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The finite output checker actually computes every annotation, verifies its
reference and first jet, and takes maxima of the exact original exponents.
Its theorem is about evaluation of those arithmetic circuits, including signs.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.AnnotatedFiniteFamily
open Lean.Grind
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)

/-- Successful literal annotations preserve the sign of every nonzero reference. -/
theorem annotated_sign (e : Expr) (a : Annotation) (ha : annotate e=some a)
    (hzero : a.jet.value≠0) (u : Rat) (hu : InDomain (signDomain a) u) :
    ∃ v, e.eval u=some v ∧ (0<v ↔ 0<a.jet.value) ∧ (v<0 ↔ a.jet.value<0) := by
  have hs := annotate_sound e a ha
  have huold := domain_restrict a.domain (signDomain a) (signDomain_extends a) u hu
  obtain ⟨t,ht,hb⟩ := hs.2 0 0 u (domain_zero _) (domain_zero _) huold
  have hj := table_zero_jet e u t ht
  have he : a.jet=⟨t.v0,t.d01⟩ := Option.some.inj (hs.1.symm.trans hj)
  have hev : a.jet.value=t.v0 := congrArg Jet.value he
  have hLip := table_lipschitz_at_zero e u t _ _ _ hu.1 ht hb
  rw [← hev] at hLip
  have hQuarter : u*val a.bounds.first≤radius (reciprocalExponent a.jet.value)/4 := by
    cases hd : a.bounds.first with
    | none =>
      change u*0≤_
      have hp := radius_pos (reciprocalExponent a.jet.value)
      grind
    | some d =>
      change u*power d≤_
      apply quarter_domain (reciprocalExponent a.jet.value) d (signDomain a) _ u hu.1 hu.2
      simp only [signDomain,hd]
      omega
  have hlower := reciprocal_lower_bound a.jet.value hzero
  have hrad := radius_pos (reciprocalExponent a.jet.value)
  refine ⟨t.v2,(table_values e 0 0 u t ht).2.2,?_,?_⟩ <;>
    unfold Bounded at hLip <;> rcases hlower with hp | hn <;> grind

structure Coordinate where
  circuit : Expr
  reference : Rat
  deriving Repr

structure CoordinateCertificate where
  annotations : List Annotation
  domain : Nat
  error : Nat
  deriving Repr

def secondExponent (a : Annotation) : Nat := a.bounds.second.getD 0

/-- A checked local condition, not an assumed correctness field. -/
def checkCoordinate (c : Coordinate) : Option Annotation := do
  let a ← annotate c.circuit
  if a.jet.value=c.reference ∧ a.jet.slope=0 then some a else none

def checkCoordinates : List Coordinate → Option CoordinateCertificate
  | [] => some ⟨[],0,0⟩
  | c::cs => do
    let a ← checkCoordinate c
    let t ← checkCoordinates cs
    return ⟨a::t.annotations,max a.domain t.domain,max (secondExponent a) t.error⟩

/-- Ordered pairwise association is retained by the checker. -/
theorem checkCoordinates_entries (cs : List Coordinate) (out : CoordinateCertificate)
    (ho : checkCoordinates cs=some out) :
    ∀ c, c∈cs → ∃ a, annotate c.circuit=some a ∧ a.jet.value=c.reference ∧
      a.jet.slope=0 ∧ a.domain≤out.domain ∧ secondExponent a≤out.error := by
  induction cs generalizing out with
  | nil => intro c hc; simp at hc
  | cons c cs ih =>
    unfold checkCoordinates at ho
    obtain ⟨a,ha,ht⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨t,hct,hout⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj hout
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · unfold checkCoordinate at ha
      obtain ⟨b,hb,hg⟩ := Option.bind_eq_some_iff.mp ha
      split at hg
      next hjet =>
        cases Option.some.inj hg
        exact ⟨a,hb,hjet.1,hjet.2,by simp; omega,by simp; omega⟩
      next => simp at hg
    · obtain ⟨b,hb,hj0,hj1,hd,he⟩ := ih t hct d hd
      exact ⟨b,hb,hj0,hj1,by simp; omega,by simp; omega⟩

theorem val_second_le (a : Annotation) (A : Nat) (h : secondExponent a≤A) :
    val a.bounds.second≤power A := by
  cases he : a.bounds.second with
  | none => exact power_nonneg A
  | some k =>
    change power k≤power A
    apply power_mono k A
    simpa [secondExponent,he] using h

/-- Every coordinate of the actual finite output has the common quadratic bound. -/
theorem checked_coordinates_sound (cs : List Coordinate) (out : CoordinateCertificate)
    (ho : checkCoordinates cs=some out) (u : Rat) (hu : InDomain out.domain u) :
    ∀ c, c∈cs → ∃ v, c.circuit.eval u=some v ∧
      Bounded (v-c.reference) (power out.error*u*u) := by
  intro c hc
  obtain ⟨a,ha,hj0,hj1,hd,he⟩ := checkCoordinates_entries cs out ho c hc
  obtain ⟨v,hv,herr⟩ := annotated_coordinate_error c.circuit a ha hj1 u
    (domain_restrict a.domain out.domain hd u hu)
  rw [hj0] at herr
  refine ⟨v,hv,bounded_mono _ _ _ herr ?_⟩
  have h0 := val_second_le a out.error he
  have h1 := Rat.mul_le_mul_of_nonneg_right h0 hu.1
  exact Rat.mul_le_mul_of_nonneg_right h1 hu.1

structure SignCondition where
  circuit : Expr
  positive : Bool
  deriving Repr

def checkSign (s : SignCondition) : Option Annotation := do
  let a ← annotate s.circuit
  if (if s.positive then 0<a.jet.value else a.jet.value≠0) then some a else none

def checkSigns : List SignCondition → Option Nat
  | [] => some 0
  | s::ss => do
    let a ← checkSign s
    let k ← checkSigns ss
    return max (signDomain a) k

theorem checkSigns_entries (ss : List SignCondition) (k : Nat) (hk : checkSigns ss=some k) :
    ∀ s, s∈ss → ∃ a, annotate s.circuit=some a ∧
      (if s.positive then 0<a.jet.value else a.jet.value≠0) ∧ signDomain a≤k := by
  induction ss generalizing k with
  | nil => intro s hs; simp at hs
  | cons s ss ih =>
    unfold checkSigns at hk
    obtain ⟨a,ha,ht⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨d,hcd,hout⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj hout
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · unfold checkSign at ha
      obtain ⟨b,hb,hg⟩ := Option.bind_eq_some_iff.mp ha
      by_cases hjet : (if t.positive then 0<b.jet.value else b.jet.value≠0)
      · simp only [hjet,↓reduceIte] at hg
        cases Option.some.inj hg
        exact ⟨a,hb,hjet,Nat.le_max_left _ _⟩
      · simp only [hjet,↓reduceIte] at hg
        cases hg
    · obtain ⟨b,hb,hj,hbd⟩ := ih d hcd t ht
      exact ⟨b,hb,hj,by omega⟩

/-- Includes positive physical face areas and nonzero vertical unit-normal
components, with the exact sign-domain maximum used in coordinate_certificate. -/
theorem checked_signs_sound (ss : List SignCondition) (k : Nat) (hk : checkSigns ss=some k)
    (u : Rat) (hu : InDomain k u) :
    ∀ s, s∈ss → ∃ v, s.circuit.eval u=some v ∧ (if s.positive then 0<v else v≠0) := by
  intro s hs
  obtain ⟨a,ha,hj,hd⟩ := checkSigns_entries ss k hk s hs
  have hz : a.jet.value≠0 := by cases hp : s.positive <;> simp [hp] at hj <;> grind
  obtain ⟨v,hv,hpos,hneg⟩ := annotated_sign s.circuit a ha hz u
    (domain_restrict _ _ hd u hu)
  refine ⟨v,hv,?_⟩
  cases hp : s.positive <;> simp only [hp,Bool.false_eq_true,↓reduceIte] at hj ⊢
  · intro hv0
    have hn := hneg.mpr
    have hp' := hpos.mpr
    grind
  · exact hpos.mpr hj

/-- The actual schedule's A0 inequality puts u=s² in the certified domain. -/
theorem schedule_domain (p : ConvexUnfolding.SectionB.FiniteSchedule.Inputs) :
    InDomain p.A0 ((radius (ConvexUnfolding.SectionB.FiniteSchedule.squeezePower p))*
      (radius (ConvexUnfolding.SectionB.FiniteSchedule.squeezePower p))) := by
  have hc := (ConvexUnfolding.SectionB.FiniteSchedule.squeeze_constraints p).1
  let K := ConvexUnfolding.SectionB.FiniteSchedule.squeezePower p
  have hpos := radius_nonneg K
  refine ⟨Rat.mul_nonneg hpos hpos,?_⟩
  have he : radius (2*K)=radius K*radius K := by
    unfold radius
    rw [show 2*K=K+K by omega,power_add]
    grind
  rw [← he]
  exact radius_mono p.A0 (2*K) hc

end ConvexUnfolding.SectionC.AnnotatedFiniteFamily
