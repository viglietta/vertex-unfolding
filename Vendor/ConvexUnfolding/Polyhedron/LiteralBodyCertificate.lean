module

public import ConvexUnfolding.Polyhedron.StellarOrientation

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Actual finite coordinate_certificate semantics for literal stellar outputs. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.LiteralBodyCertificate
open Lean.Grind
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionC.AnnotatedFiniteFamily
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionC.StellarOrientation
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.StellarHistoryJet (Step)
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)

/-- Literal final physical face-area expression from the reference program. -/
def physicalArea (f : EFacet) : Expr :=
  let e := f.p1.sub f.p0
  let g := f.p2.sub f.p0
  (e.x*g.y-e.y*g.x)/(2*f.normal.z)

theorem physicalArea_value (f : EFacet) :
    (totalJet (physicalArea f)).value=(totalJet (area f)).value/2 := by
  unfold physicalArea area
  simp only [total_div,total_mul,total_two,Jet.div,Jet.mul,Jet.inv,Jet.constant]
  grind

theorem physicalArea_safe (f : EFacet) (hf : f.Good) : Safe (physicalArea f) := by
  have he := E3.sub_safe f.p1 f.p0 hf.1.2.1 hf.1.1
  have hg := E3.sub_safe f.p2 f.p0 hf.1.2.2.1 hf.1.1
  have hc := hf.2.2.2.2.1.1
  have hnz : (totalJet (2*f.normal.z)).value≠0 := by
    change 2*f.jet.normal.z.value≠0
    grind
  exact safe_div _ _ (safe_sub _ _ (safe_mul _ _ he.1 hg.2.1) (safe_mul _ _ he.2.1 hg.1))
    (safe_mul _ _ (safe_const 2) hf.1.2.2.2.2.2) hnz

def normals (fs : List EFacet) : List Expr := fs.flatMap fun f => [f.normal.x,f.normal.y,f.normal.z]
def signs (fs : List EFacet) : List SignCondition :=
  fs.flatMap fun f => [⟨physicalArea f,true⟩,⟨f.normal.z,false⟩]

def checkDomains : List Expr → Option Nat
  | [] => some 0
  | e::es => do
    let a ← annotate e
    let k ← checkDomains es
    return max a.domain k

theorem checkDomains_complete (es : List Expr) (hs : ∀ e, e∈es → Safe e) :
    ∃ k, checkDomains es=some k := by
  induction es with
  | nil => exact ⟨0,rfl⟩
  | cons e es ih =>
    obtain ⟨a,ha,hj⟩ := safe_annotation e (hs e (by simp))
    obtain ⟨k,hk⟩ := ih (by intro t ht; exact hs t (by simp [ht]))
    exact ⟨max a.domain k,by simp [checkDomains,ha,hk]⟩

theorem checkDomains_entries (es : List Expr) (k : Nat) (hk : checkDomains es=some k) :
    ∀ e, e∈es → ∃ a, annotate e=some a ∧ a.domain≤k := by
  induction es generalizing k with
  | nil => intro e he; simp at he
  | cons e es ih =>
    unfold checkDomains at hk
    obtain ⟨a,ha,hrest⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨d,hd,hout⟩ := Option.bind_eq_some_iff.mp hrest
    cases Option.some.inj hout
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨a,ha,Nat.le_max_left _ _⟩
    · obtain ⟨b,hb,hbd⟩ := ih d hd t ht
      exact ⟨b,hb,by omega⟩

theorem checkDomains_sound (es : List Expr) (k : Nat) (hk : checkDomains es=some k)
    (u : Rat) (hu : InDomain k u) : ∀ e, e∈es → ∃ v, e.eval u=some v := by
  intro e he
  obtain ⟨a,ha,hd⟩ := checkDomains_entries es k hk e he
  have h := annotate_sound e a ha
  have hu' := domain_restrict a.domain k hd u hu
  obtain ⟨t,ht,hb⟩ := h.2 u u u hu' hu' hu'
  exact ⟨t.v0,(table_values e u u u t ht).1⟩

def CorrectSign (s : SignCondition) : Prop :=
  Safe s.circuit ∧ (if s.positive then 0<(totalJet s.circuit).value else (totalJet s.circuit).value≠0)

theorem signs_correct (fs : List EFacet) (hf : ∀ f, f∈fs → Oriented f) :
    ∀ s, s∈signs fs → CorrectSign s := by
  intro s hs
  obtain ⟨f,hfm,hsm⟩ := List.mem_flatMap.mp hs
  have hfg := hf f hfm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hsm
  rcases hsm with rfl | rfl
  · refine ⟨physicalArea_safe f hfg.1,?_⟩
    change 0<(totalJet (physicalArea f)).value
    rw [physicalArea_value]
    have hp := hfg.2
    grind
  · refine ⟨hfg.1.1.2.2.2.2.2,?_⟩
    change (totalJet f.normal.z).value≠0
    have hc := hfg.1.2.2.2.2.1.1
    change f.jet.normal.z.value≠0
    grind

theorem normals_safe (fs : List EFacet) (hf : ∀ f, f∈fs → Oriented f) :
    ∀ e, e∈normals fs → Safe e := by
  intro e he
  obtain ⟨f,hfm,hem⟩ := List.mem_flatMap.mp he
  have hfn := (hf f hfm).1.1.2.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hem
  rcases hem with rfl | rfl | rfl
  · exact hfn.1
  · exact hfn.2.1
  · exact hfn.2.2

theorem checkSign_complete (s : SignCondition) (hs : CorrectSign s) :
    ∃ a, checkSign s=some a := by
  obtain ⟨a,ha,hj⟩ := safe_annotation s.circuit hs.1
  have hcond : (if s.positive then 0<a.jet.value else a.jet.value≠0) := by rw [hj]; exact hs.2
  exact ⟨a,by simp [checkSign,ha,hcond]⟩

theorem checkSigns_complete (ss : List SignCondition) (hs : ∀ s, s∈ss → CorrectSign s) :
    ∃ k, checkSigns ss=some k := by
  induction ss with
  | nil => exact ⟨0,rfl⟩
  | cons s ss ih =>
    obtain ⟨a,ha⟩ := checkSign_complete s (hs s (by simp))
    obtain ⟨k,hk⟩ := ih (by intro t ht; exact hs t (by simp [ht]))
    exact ⟨max (signDomain a) k,by simp [checkSigns,ha,hk]⟩

structure Certificate where
  domain : Nat
  error : Nat
  deriving Repr, DecidableEq

/-- Exact max rule of coordinate_certificate, including all normal domains,
positive physical areas, and the nonzero vertical normal components. -/
def checkBody (fs : List EFacet) : Option Certificate := do
  let coords ← checkCoordinates (coordinates fs)
  let ns ← checkDomains (normals fs)
  let ss ← checkSigns (signs fs)
  return ⟨max coords.domain (max ns ss),coords.error⟩

theorem checkBody_complete (fs : List EFacet) (hf : ∀ f, f∈fs → Oriented f) :
    ∃ cert, checkBody fs=some cert := by
  obtain ⟨cc,hc⟩ := coordinates_check_complete (coordinates fs)
    (coordinates_correct fs (by intro f hm; exact (hf f hm).1))
  obtain ⟨nd,hn⟩ := checkDomains_complete (normals fs) (normals_safe fs hf)
  obtain ⟨sd,hs⟩ := checkSigns_complete (signs fs) (signs_correct fs hf)
  exact ⟨⟨max cc.domain (max nd sd),cc.error⟩,by simp [checkBody,hc,hn,hs]⟩

def SemanticBounds (fs : List EFacet) (cert : Certificate) : Prop :=
  ∀ u, InDomain cert.domain u →
    (∀ c, c∈coordinates fs → ∃ v, c.circuit.eval u=some v ∧
      Bounded (v-c.reference) (power cert.error*u*u)) ∧
    (∀ e, e∈normals fs → ∃ v, e.eval u=some v) ∧
    (∀ s, s∈signs fs → ∃ v, s.circuit.eval u=some v ∧ (if s.positive then 0<v else v≠0))

theorem checkBody_sound (fs : List EFacet) (cert : Certificate) (hc : checkBody fs=some cert) :
    SemanticBounds fs cert := by
  unfold checkBody at hc
  obtain ⟨cc,hcc,hrest⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨nd,hnd,hrest⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨sd,hsd,hout⟩ := Option.bind_eq_some_iff.mp hrest
  cases Option.some.inj hout
  intro u hu
  exact ⟨checked_coordinates_sound _ cc hcc u (domain_restrict _ _ (by simp; omega) u hu),
    checkDomains_sound _ nd hnd u (domain_restrict _ _ (by simp; omega) u hu),
    checked_signs_sound _ sd hsd u (domain_restrict _ _ (by simp; omega) u hu)⟩

/-- Full actual construction-to-domain/error/sign bridge for every finite
positive-barycentric independent-relief stellar history. -/
theorem literal_history_certificate (fs : List EFacet) (ss : List Step) (out : List EFacet)
    (hf : ∀ f, f∈fs → Oriented f) (hs : ∀ s, s∈ss → PositiveBirth s.birth)
    (ho : LiteralStellarHistory.history fs ss=some out) :
    ∃ cert, checkBody out=some cert ∧ SemanticBounds out cert := by
  have hout := history_oriented fs ss out hf hs ho
  obtain ⟨cert,hc⟩ := checkBody_complete out hout
  exact ⟨cert,hc,checkBody_sound out cert hc⟩

/-- The actual finite schedule evaluates all these outputs and preserves all
signs at its chosen rational squeeze; no asymptotic quantifier remains. -/
theorem scheduled_body (fs : List EFacet) (cert : Certificate)
    (hc : checkBody fs=some cert) (p : ConvexUnfolding.SectionB.FiniteSchedule.Inputs)
    (hA0 : p.A0=cert.domain) (hA : p.A=cert.error) :
    let s := radius (ConvexUnfolding.SectionB.FiniteSchedule.squeezePower p)
    (∀ c, c∈coordinates fs → ∃ v, c.circuit.eval (s*s)=some v ∧
      Bounded (v-c.reference) (power p.A*(s*s)*(s*s))) ∧
    (∀ e, e∈normals fs → ∃ v, e.eval (s*s)=some v) ∧
    (∀ a, a∈signs fs → ∃ v, a.circuit.eval (s*s)=some v ∧ (if a.positive then 0<v else v≠0)) := by
  have hdom := schedule_domain p
  rw [hA0] at hdom
  have h := checkBody_sound fs cert hc _ hdom
  simpa only [hA] using h

end ConvexUnfolding.SectionC.LiteralBodyCertificate
