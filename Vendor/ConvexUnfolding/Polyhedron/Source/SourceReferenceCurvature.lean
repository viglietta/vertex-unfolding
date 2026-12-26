module

public import ConvexUnfolding.Polyhedron.Source.SourceReferenceGradients

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The actual reference birth-curvature formula implies adjacent source-gradient
separation. Its geometric conclusion is derived from rational height data;
no desired plane-separation certificate is assumed. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceReferenceCurvature
open Lean.Grind
open ConvexUnfolding.RationalArea
open SourceReferenceGradients SourcePlaneJets SourceFanGeometry SourceFanJets
  LiteralBodyCertificate AnalyticCircuit PointwiseSpatialArea PointwiseEvaluation

/-- The height update on the actual parent (previous,root0,root1) has weight
Ychild/Yprevious at its previous apex. -/
def birthRelief (a b : Sample) : Rat := b.2-(b.1/a.1)*a.2

/-- Exact operation order of 2*area*lambda0*lambda1*lambda2. Here area is the
oriented projected double area, equal to Yprevious. -/
def birthFactor (a b : Sample) : Rat :=
  2*a.1*(b.1/a.1)*((1-b.1/a.1)/2)*((1-b.1/a.1)/2)

def initialCurvature (a b : Sample) : Rat := birthRelief a b*birthRelief a b/birthFactor a b

def curvatureAt (a b : Sample) : List Sample → Rat
  | [] => initialCurvature a b
  | c::_ => initialCurvature a b-(c.1/b.1)*initialCurvature b c

def PositiveCurvatures (a : Sample) : List Sample → Prop
  | [] => True
  | b::bs => 0<curvatureAt a b bs ∧ PositiveCurvatures b bs

theorem birthFactor_formula (a b : Sample) (ha : a.1≠0) :
    birthFactor a b=b.1*(1-b.1/a.1)*(1-b.1/a.1)/2 := by
  unfold birthFactor
  grind

theorem birthFactor_positive (a b : Sample) (hb : 0<b.1) (hab : b.1<a.1) :
    0<birthFactor a b := by
  have ha : a.1≠0 := by grind
  rewrite [birthFactor_formula a b ha]
  have hap : 0<a.1 := by grind
  have hquot : b.1/a.1<1 := (Rat.div_lt_iff hap).mpr (by grind)
  have hw : 0<1-b.1/a.1 := by grind
  have hm := Rat.mul_pos (Rat.mul_pos hb hw) hw
  have hp := Rat.mul_pos hm (show (0:Rat)<1/2 from by decide +kernel)
  grind

/-- The relief in the literal reference height update is determined by the
x-coefficient of the solved plane and its actual barycentric weight. -/
theorem relief_gradient (a b : Sample) (ha : a.1≠0) (hab : a.1≠b.1) :
    birthRelief a b=(-(edgeGradient a b).1/2)*(1-b.1/a.1) := by
  have hp := edgeGradient_incidence a b hab
  unfold birthRelief
  grind

theorem curvature_cancellation (gx y w : Rat) (hy : y≠0) (hw : w≠0) :
    ((-gx/2)*w)*((-gx/2)*w)/(y*w*w/2)=gx*gx/(2*y) := by
  grind

/-- Exact equality with the source compiler's initial R²/factor quantity.
The formula is independent of source count and of preceding source heights. -/
theorem initialCurvature_gradient (a b : Sample)
    (ha : a.1≠0) (hb : b.1≠0) (hab : a.1≠b.1) :
    initialCurvature a b=(edgeGradient a b).1*(edgeGradient a b).1/(2*b.1) := by
  have hw : 1-b.1/a.1≠0 := by grind
  unfold initialCurvature
  rewrite [birthFactor_formula a b ha,relief_gradient a b ha hab]
  exact curvature_cancellation (edgeGradient a b).1 b.1 (1-b.1/a.1) hb hw

/-- The exact later source subtraction is the difference of squared adjacent
plane x-coefficients, divided by the same positive source height coordinate. -/
theorem curvatureAt_gradient (a b c : Sample) (cs : List Sample)
    (ha : a.1≠0) (hb : b.1≠0) (hc : c.1≠0)
    (hab : a.1≠b.1) (hbc : b.1≠c.1) :
    curvatureAt a b (c::cs)=
      ((edgeGradient a b).1*(edgeGradient a b).1-
        (edgeGradient b c).1*(edgeGradient b c).1)/(2*b.1) := by
  change initialCurvature a b-(c.1/b.1)*initialCurvature b c=_
  rewrite [initialCurvature_gradient a b ha hb hab,initialCurvature_gradient b c hb hc hbc]
  grind

theorem same_y_coefficient (g h : Gradient) (p : Sample)
    (hg : g.1/2+g.2*p.1+p.2=0) (hh : h.1/2+h.2*p.1+p.2=0)
    (he : g.2=h.2) : g.1=h.1 := by grind

theorem positive_adjacent_separation (a b c : Sample) (cs : List Sample)
    (ha : a.1≠0) (hb : b.1≠0) (hc : c.1≠0)
    (hab : a.1≠b.1) (hbc : b.1≠c.1)
    (hk : 0<curvatureAt a b (c::cs)) : (edgeGradient a b).2≠(edgeGradient b c).2 := by
  intro he
  have hxy := same_y_coefficient (edgeGradient a b) (edgeGradient b c) b
    (edgeGradient_incidence a b hab).2 (edgeGradient_incidence b c hbc).1 he
  have hK := curvatureAt_gradient a b c cs ha hb hc hab hbc
  rewrite [hxy] at hK
  grind

theorem positive_terminal_separation (a b : Sample)
    (ha : a.1≠0) (hb : b.1≠0) (hab : a.1≠b.1)
    (hk : 0<initialCurvature a b) : (edgeGradient a b).2≠(terminalGradient b).2 := by
  intro he
  have hxy := same_y_coefficient (edgeGradient a b) (terminalGradient b) b
    (edgeGradient_incidence a b hab).2 (terminalGradient_incidence b hb) he
  change (edgeGradient a b).1=0 at hxy
  have hK := initialCurvature_gradient a b ha hb hab
  rewrite [hxy] at hK
  grind

/-- Exact connection to a reference height produced by the literal affine
parent-height update plus its own independent relief. -/
theorem birthRelief_updated (a b : Sample) (rho : Rat)
    (hh : b.2=(b.1/a.1)*a.2+rho) : birthRelief a b=rho := by
  unfold birthRelief
  grind

theorem initialCurvature_updated (a b : Sample) (rho : Rat)
    (hh : b.2=(b.1/a.1)*a.2+rho) : initialCurvature a b=rho*rho/birthFactor a b := by
  unfold initialCurvature
  rewrite [birthRelief_updated a b rho hh]
  rfl

/-- The actual positive-curvature invariant supplies every adjacent-gradient
inequality required by the independent source-plane constructor. -/
theorem positive_curvatures_separated (a : Sample) (ps : List Sample)
    (ho : YOrder a ps) (hk : PositiveCurvatures a ps) :
    Separated (firstGradient a ps) (tailGradients a ps) := by
  induction ps generalizing a with
  | nil => trivial
  | cons b ps ih =>
    have hay := yorder_positive a (b::ps) ho
    have hby := yorder_positive b ps ho.2
    have ha : a.1≠0 := by grind
    have hb : b.1≠0 := by grind
    have hab : a.1≠b.1 := by have h := ho.1; grind
    change Separated (edgeGradient a b) (referenceGradients b ps)
    rewrite [referenceGradients_decomposition]
    refine ⟨?_,ih b ho.2 hk.2⟩
    cases ps with
    | nil => exact positive_terminal_separation a b ha hb hab hk.1
    | cons c cs =>
      have hcy := yorder_positive c cs ho.2.2
      have hc : c.1≠0 := by grind
      have hbc : b.1≠c.1 := by have h := ho.2.1; grind
      exact positive_adjacent_separation a b c cs ha hb hc hab hbc hk.1

/-- No adjacent-plane nonzero condition is assumed: it follows from the
actual positive reference curvatures and the actual decreasing coordinates. -/
theorem curvature_reference_order (a : Sample) (ps : List Sample)
    (ho : YOrder a ps) (hk : PositiveCurvatures a ps) :
    ReferenceOrder a.1 (firstGradient a ps) (tailGradients a ps) :=
  reference_order a ps ho (positive_curvatures_separated a ps ho hk)

theorem curvature_fan_oriented (y : Rat) (ps : List Sample)
    (ho : YOrder (y,0) ps) (hk : PositiveCurvatures (y,0) ps) :
    ∀ f, f∈fan (flatRoot y) (firstGradient (y,0) ps) (tailGradients (y,0) ps) →
      StellarOrientation.Oriented f :=
  flat_fan_oriented y _ _ (curvature_reference_order (y,0) ps ho hk)
    (initial_boundary y ps ho) (terminal_x_zero (y,0) ps)

/-- The unchanged generated reference gradients and independent source fan
have a computed domain certificate and actual positive unique spatial areas.
The remaining scalar premise is positivity of the actual curvature values,
which is the separate rounded-relief compiler's quantitative obligation. -/
theorem curvature_fan_spatial_certificate (y : Rat) (ps : List Sample)
    (ho : YOrder (y,0) ps) (hk : PositiveCurvatures (y,0) ps) :
    ∃ cert, checkBody (fan (flatRoot y) (firstGradient (y,0) ps) (tailGradients (y,0) ps))=some cert ∧
      SemanticBounds (fan (flatRoot y) (firstGradient (y,0) ps) (tailGradients (y,0) ps)) cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        ∀ f, f∈fan (flatRoot y) (firstGradient (y,0) ps) (tailGradients (y,0) ps) →
          PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
          (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
          0<value (s*s) (physicalArea f) ∧
          IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
          ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) :=
  flat_fan_spatial_certificate y _ _ (curvature_reference_order (y,0) ps ho hk)
    (initial_boundary y ps ho) (terminal_x_zero (y,0) ps)

end ConvexUnfolding.SectionC.SourceReferenceCurvature
