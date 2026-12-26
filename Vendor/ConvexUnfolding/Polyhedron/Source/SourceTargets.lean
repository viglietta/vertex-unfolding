module

public import ConvexUnfolding.Polyhedron.Source.SourceHeightCompiler
public import ConvexUnfolding.Polyhedron.Source.SourceRounding

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Literal backward source targets, actual integer-square-root reliefs, and the
algebraic error transfer to actual compiled heights and source curvature. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceTargets
open Lean.Grind
open SourceReferenceGradients SourceReferenceCurvature SourceHeightCompiler
  SourceFanGeometry SourceFanJets SourceRounding
  LiteralBodyCertificate AnalyticCircuit PointwiseSpatialArea PointwiseEvaluation
  CircuitBounds DyadicBounds

structure Weighted where
  y : Rat
  weight : Nat
  deriving Repr

structure Target where
  item : Weighted
  wanted : Rat
  deriving Repr

def mass (nu : Rat) (T : Nat) (r : Weighted) : Rat := nu*((r.weight:Rat)/(T:Rat))

def requested (nu : Rat) (T : Nat) (r : Weighted) (rest : List Target) : Rat :=
  mass nu T r+match rest with
    | [] => 0
    | next::_ => (next.item.y/r.y)*next.wanted

/-- One recursive backward pass, exactly the wanted_i recurrence of the
reference source compiler. The already computed tail is used once. -/
def targets (nu : Rat) (T : Nat) : List Weighted → List Target
  | [] => []
  | r::rs =>
      let ts := targets nu T rs
      ⟨r,requested nu T r ts⟩::ts

def Consistent (nu : Rat) (T : Nat) : List Target → Prop
  | [] => True
  | r::rs => r.wanted=requested nu T r.item rs ∧ Consistent nu T rs

def WeightedOrder (previousY : Rat) : List Weighted → Prop
  | [] => 0<previousY
  | r::rs => r.y<previousY ∧ WeightedOrder r.y rs

def Ordered (previousY : Rat) : List Target → Prop
  | [] => 0<previousY
  | r::rs => r.item.y<previousY ∧ Ordered r.item.y rs

def roundedInput (previousY : Rat) (bits : Nat) (r : Target) : Input :=
  (r.item.y,floorSqrt (factor previousY r.item.y*r.wanted) bits)

def roundedInputs (previousY : Rat) (bits : Nat) : List Target → List Input
  | [] => []
  | r::rs => roundedInput previousY bits r::roundedInputs r.item.y bits rs

def actualInitial (previousY : Rat) (bits : Nat) (r : Target) : Rat :=
  let c := factor previousY r.item.y
  let rho := floorSqrt (c*r.wanted) bits
  rho*rho/c

def Errors (previousY : Rat) (bits : Nat) (tol : Rat) : List Target → Prop
  | [] => True
  | r::rs => (0≤r.wanted-actualInitial previousY bits r ∧
      r.wanted-actualInitial previousY bits r<tol) ∧ Errors r.item.y bits tol rs

theorem targets_consistent (nu : Rat) (T : Nat) (rs : List Weighted) :
    Consistent nu T (targets nu T rs) := by
  induction rs with
  | nil => trivial
  | cons r rs ih => exact ⟨rfl,ih⟩

theorem targets_items (nu : Rat) (T : Nat) (rs : List Weighted) :
    (targets nu T rs).map Target.item=rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [targets,List.map_cons,ih]

theorem targets_ordered (nu : Rat) (T : Nat) (rs : List Weighted)
    (y : Rat) (ho : WeightedOrder y rs) : Ordered y (targets nu T rs) := by
  induction rs generalizing y with
  | nil => exact ho
  | cons r rs ih => exact ⟨ho.1,ih r.y ho.2⟩

theorem ordered_positive (y : Rat) (rs : List Target) (ho : Ordered y rs) : 0<y := by
  induction rs generalizing y with
  | nil => exact ho
  | cons r rs ih =>
    have hp := ih r.item.y ho.2
    have hlt := ho.1
    grind

theorem roundedInputs_length (y : Rat) (bits : Nat) (rs : List Target) :
    (roundedInputs y bits rs).length=rs.length := by
  induction rs generalizing y with
  | nil => rfl
  | cons r rs ih => simp only [roundedInputs,List.length_cons,ih]

theorem roundedInputs_order (y : Rat) (bits : Nat) (rs : List Target) (ho : Ordered y rs) :
    YOrder (y,0) (roundedInputs y bits rs) := by
  induction rs generalizing y with
  | nil => exact ho
  | cons r rs ih =>
    refine ⟨ho.1,?_⟩
    exact (yorder_height_irrelevant (r.item.y,0) (roundedInput y bits r)
      (roundedInputs r.item.y bits rs) rfl).mp (ih r.item.y ho.2)

theorem rounded_initial (y : Rat) (bits : Nat) (r : Target) :
    initial y (roundedInput y bits r)=actualInitial y bits r := rfl

/-- One-sided square-root errors transfer through the exact backward target
recurrence. Only the current error and nonnegative next error are needed for
the strict lower curvature margin. -/
theorem curvature_margin (wanted nextWanted actual nextActual beta requestedMass tol : Rat)
    (hrec : wanted=requestedMass+beta*nextWanted) (hb : 0≤beta)
    (he : wanted-actual<tol) (hn : 0≤nextWanted-nextActual) :
    requestedMass-tol<actual-beta*nextActual := by
  have hp := Rat.mul_nonneg hb hn
  grind

/-- The full error lies between minus and plus the same tolerance whenever
the next parent weight is at most one. -/
theorem curvature_error (wanted nextWanted actual nextActual beta requestedMass tol : Rat)
    (hrec : wanted=requestedMass+beta*nextWanted) (hb : 0≤beta) (hb1 : beta≤1)
    (he0 : 0≤wanted-actual) (he : wanted-actual<tol)
    (hn0 : 0≤nextWanted-nextActual) (hn : nextWanted-nextActual<tol) :
    -tol<actual-beta*nextActual-requestedMass ∧
      actual-beta*nextActual-requestedMass<tol := by
  have hlo := curvature_margin wanted nextWanted actual nextActual beta requestedMass tol hrec hb he hn0
  have hp := Rat.mul_nonneg (show 0≤1-beta by grind) hn0
  grind

/-- All actual rounded reliefs have strictly positive resulting source
curvatures once the proved numerical initial-error bound is small enough. -/
theorem roundedInputs_positive (nu : Rat) (T : Nat) (y : Rat) (bits : Nat) (tol : Rat)
    (rs : List Target) (hc : Consistent nu T rs) (ho : Ordered y rs)
    (he : Errors y bits tol rs) (hm : ∀r, r∈rs → tol<mass nu T r.item) :
    InputPositiveCurvatures y (roundedInputs y bits rs) := by
  induction rs generalizing y with
  | nil => trivial
  | cons r rs ih =>
    have hmass := hm r (by simp)
    refine ⟨?_,ih r.item.y hc.2 ho.2 he.2 (fun t ht => hm t (List.mem_cons_of_mem _ ht))⟩
    cases rs with
    | nil =>
      change 0<actualInitial y bits r
      have hrec := hc.1
      change r.wanted=mass nu T r.item+0 at hrec
      have herr := he.1.2
      grind
    | cons next rest =>
      change 0<actualInitial y bits r-(next.item.y/r.item.y)*actualInitial r.item.y bits next
      have hy := ordered_positive r.item.y (next::rest) ho.2
      have hny := ordered_positive next.item.y rest ho.2.2
      have hprod := Rat.mul_nonneg (Rat.le_of_lt hny) (Rat.le_of_lt (inverse_positive r.item.y hy))
      have hbeta : 0≤next.item.y/r.item.y := by grind
      have hrec := hc.1
      change r.wanted=mass nu T r.item+(next.item.y/r.item.y)*next.wanted at hrec
      have hmargin := curvature_margin r.wanted next.wanted (actualInitial y bits r)
        (actualInitial r.item.y bits next) (next.item.y/r.item.y) (mass nu T r.item) tol
        hrec hbeta he.1.2 he.2.1.1
      grind

theorem mass_lower (nu : Rat) (T : Nat) (r : Weighted)
    (hn : 0<nu) (hT : 0<T) (hw : 0<r.weight) : nu/(T:Rat)≤mass nu T r := by
  have ht : 0<(T:Rat) := Rat.natCast_pos.mpr hT
  have hwi : 1≤(r.weight:Rat) := by
    have h := Rat.natCast_le_natCast.mpr (show 1≤r.weight by omega)
    simpa only [Rat.natCast_ofNat] using h
  have hp := Rat.mul_pos hn (inverse_positive (T:Rat) ht)
  have hnonnegative := Rat.mul_nonneg (Rat.le_of_lt hp) (show 0≤(r.weight:Rat)-1 by grind)
  unfold mass
  grind

/-- Actual target construction and actual integer square roots feed the
actual height-list and independent source-plane certificate. Numerical error
bounds are explicit here and are discharged by the finite-precision module. -/
theorem rounded_source_spatial_certificate (nu : Rat) (T : Nat) (y : Rat)
    (bits : Nat) (tol : Rat) (rs : List Weighted)
    (hn : 0<nu) (hT : 0<T) (hw : ∀r, r∈rs → 0<r.weight)
    (ho : WeightedOrder y rs) (htol : tol<nu/(T:Rat))
    (he : Errors y bits tol (targets nu T rs)) :
    let inputs := roundedInputs y bits (targets nu T rs)
    let ps := heightSamples (y,0) inputs
    ∃ cert, checkBody (fan (flatRoot y) (firstGradient (y,0) ps) (tailGradients (y,0) ps))=some cert ∧
      SemanticBounds (fan (flatRoot y) (firstGradient (y,0) ps) (tailGradients (y,0) ps)) cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        ∀ f, f∈fan (flatRoot y) (firstGradient (y,0) ps) (tailGradients (y,0) ps) →
          PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
          (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
          0<value (s*s) (physicalArea f) ∧
          IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
          ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  have ho' := targets_ordered nu T rs y ho
  apply height_compiler_spatial_certificate y (roundedInputs y bits (targets nu T rs))
    (roundedInputs_order y bits _ ho')
  apply roundedInputs_positive nu T y bits tol (targets nu T rs)
    (targets_consistent nu T rs) ho' he
  intro r hr
  have hitem : r.item∈rs := by
    rewrite [←targets_items nu T rs]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have h := mass_lower nu T r.item hn hT (hw r.item hitem)
  grind

end ConvexUnfolding.SectionC.SourceTargets
