module

public import ConvexUnfolding.Polyhedron.Source.SourceReferenceCurvature

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The literal affine reference-height recurrence realizes the independently
chosen source reliefs and their exact curvature quantities. All input records
contain only rational placement/relief data, never correctness fields. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceHeightCompiler
open Lean.Grind
open SourceReferenceGradients SourceReferenceCurvature SourceFanGeometry SourceFanJets
  LiteralBodyCertificate AnalyticCircuit PointwiseSpatialArea PointwiseEvaluation

/-- An input pair stores (projected y coordinate, independent vertical relief). -/
abbrev Input := Rat×Rat

def heightStep (previous : Sample) (r : Input) : Sample :=
  (r.1,(r.1/previous.1)*previous.2+r.2)

def heightSamples (previous : Sample) : List Input → List Sample
  | [] => []
  | r::rs => heightStep previous r::heightSamples (heightStep previous r) rs

def factor (previousY currentY : Rat) : Rat :=
  2*previousY*(currentY/previousY)*((1-currentY/previousY)/2)*((1-currentY/previousY)/2)

def initial (previousY : Rat) (r : Input) : Rat := r.2*r.2/factor previousY r.1

def actualCurvature (previousY : Rat) (r : Input) : List Input → Rat
  | [] => initial previousY r
  | next::_ => initial previousY r-(next.1/r.1)*initial r.1 next

def InputPositiveCurvatures (previousY : Rat) : List Input → Prop
  | [] => True
  | r::rs => 0<actualCurvature previousY r rs ∧ InputPositiveCurvatures r.1 rs

theorem heightSamples_length (a : Sample) (rs : List Input) :
    (heightSamples a rs).length=rs.length := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih => simp only [heightSamples,List.length_cons,ih]

theorem heightSamples_coordinates (a : Sample) (rs : List Input) :
    (heightSamples a rs).map Prod.fst=rs.map Prod.fst := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih => simp only [heightSamples,List.map_cons,heightStep,ih]

theorem yorder_height_irrelevant (a b : Sample) (rs : List Sample) (h : a.1=b.1) :
    YOrder a rs ↔ YOrder b rs := by
  cases rs <;> simp only [YOrder,h]

theorem heightSamples_order (a : Sample) (rs : List Input) (ho : YOrder (a.1,0) rs) :
    YOrder a (heightSamples a rs) := by
  induction rs generalizing a with
  | nil => exact ho
  | cons r rs ih => exact ⟨ho.1,ih (heightStep a r)
      ((yorder_height_irrelevant r ((heightStep a r).1,0) rs rfl).mp ho.2)⟩

theorem heightStep_factor (a : Sample) (r : Input) :
    birthFactor a (heightStep a r)=factor a.1 r.1 := rfl

theorem heightStep_initial (a : Sample) (r : Input) :
    initialCurvature a (heightStep a r)=initial a.1 r := by
  have hh : (heightStep a r).2=((heightStep a r).1/a.1)*a.2+r.2 := rfl
  rewrite [initialCurvature_updated a (heightStep a r) r.2 hh,heightStep_factor]
  rfl

theorem heightStep_curvature (a : Sample) (r : Input) (rs : List Input) :
    curvatureAt a (heightStep a r) (heightSamples (heightStep a r) rs)=actualCurvature a.1 r rs := by
  cases rs with
  | nil => exact heightStep_initial a r
  | cons next rs =>
    change initialCurvature a (heightStep a r)-
      ((heightStep (heightStep a r) next).1/(heightStep a r).1)*
        initialCurvature (heightStep a r) (heightStep (heightStep a r) next)=_
    rewrite [heightStep_initial,heightStep_initial]
    rfl

/-- The actual height-list execution realizes every exact scalar source
curvature in order, including the subtraction caused by the next insertion. -/
theorem heightSamples_positive_curvatures (a : Sample) (rs : List Input)
    (hk : InputPositiveCurvatures a.1 rs) : PositiveCurvatures a (heightSamples a rs) := by
  induction rs generalizing a with
  | nil => trivial
  | cons r rs ih =>
    refine ⟨?_,ih (heightStep a r) hk.2⟩
    rewrite [heightStep_curvature]
    exact hk.1

/-- Deterministically assembled actual heights, actual solved gradients and
the actual independent source fan all have the computed spatial certificate.
Only rational input ordering and the actual scalar curvatures are premises. -/
theorem height_compiler_spatial_certificate (y : Rat) (rs : List Input)
    (ho : YOrder (y,0) rs) (hk : InputPositiveCurvatures y rs) :
    let ps := heightSamples (y,0) rs
    ∃ cert, checkBody (fan (flatRoot y) (firstGradient (y,0) ps) (tailGradients (y,0) ps))=some cert ∧
      SemanticBounds (fan (flatRoot y) (firstGradient (y,0) ps) (tailGradients (y,0) ps)) cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        ∀ f, f∈fan (flatRoot y) (firstGradient (y,0) ps) (tailGradients (y,0) ps) →
          PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
          (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
          0<value (s*s) (physicalArea f) ∧
          IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
          ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  exact curvature_fan_spatial_certificate y (heightSamples (y,0) rs)
    (heightSamples_order (y,0) rs ho) (heightSamples_positive_curvatures (y,0) rs hk)

end ConvexUnfolding.SectionC.SourceHeightCompiler
