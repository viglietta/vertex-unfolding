module

public import ConvexUnfolding.Polyhedron.Source.SourceFanJets

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Literal reference_gradients solve2 arithmetic for reference samples (Y,H),
whose projected x-coordinate is exactly one half. The final horizontal base
plane and every independently solved adjacent source point are derived. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceReferenceGradients
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open DividedDifference ExprSafety PointwiseEvaluation LiteralStellarBirth
  SourcePlaneLiteral SourcePlaneJets SourceFanGeometry SourceFanJets
  LiteralBodyCertificate AnalyticCircuit PointwiseSpatialArea

abbrev Sample := Rat×Rat

def samplePoint (p : Sample) : Q3 := ⟨1/2,p.1,p.2⟩

/-- Exact operation order of solve2((1/2,Ya),(1/2,Yb),-Ha,-Hb). -/
def edgeGradient (a b : Sample) : Gradient :=
  let d := (1/2:Rat)*b.1-a.1*(1/2)
  (((-a.2)*b.1-a.1*(-b.2))/d,((1/2:Rat)*(-b.2)-(-a.2)*(1/2))/d)

def terminalGradient (a : Sample) : Gradient := (0,-a.2/a.1)

/-- The loop starts at the fixed third root and ends with the last source's
base plane. On every nonempty valid source list this is the literal routine. -/
def referenceGradients (previous : Sample) : List Sample → List Gradient
  | [] => [terminalGradient previous]
  | p::ps => edgeGradient previous p::referenceGradients p ps

def firstGradient (previous : Sample) : List Sample → Gradient
  | [] => terminalGradient previous
  | p::_ => edgeGradient previous p

def tailGradients (_previous : Sample) : List Sample → List Gradient
  | [] => []
  | p::ps => referenceGradients p ps

def YOrder (previous : Sample) : List Sample → Prop
  | [] => 0<previous.1
  | p::ps => p.1<previous.1 ∧ YOrder p ps

def Separated (g : Gradient) : List Gradient → Prop
  | [] => True
  | h::hs => g.2≠h.2 ∧ Separated h hs

theorem referenceGradients_decomposition (a : Sample) (ps : List Sample) :
    referenceGradients a ps=firstGradient a ps::tailGradients a ps := by
  cases ps <;> rfl

theorem referenceGradients_length (a : Sample) (ps : List Sample) :
    (referenceGradients a ps).length=ps.length+1 := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp only [referenceGradients,List.length_cons,ih]

theorem tailGradients_length (a : Sample) (ps : List Sample) :
    (tailGradients a ps).length=ps.length := by
  cases ps with
  | nil => rfl
  | cons p ps => simp only [tailGradients,referenceGradients_length,List.length_cons]

theorem yorder_positive (a : Sample) (ps : List Sample) (h : YOrder a ps) : 0<a.1 := by
  induction ps generalizing a with
  | nil => exact h
  | cons p ps ih =>
    have hp := ih p h.2
    have hlt := h.1
    grind

theorem edgeGradient_incidence (a b : Sample) (hy : a.1≠b.1) :
    (edgeGradient a b).1/2+(edgeGradient a b).2*a.1+a.2=0 ∧
    (edgeGradient a b).1/2+(edgeGradient a b).2*b.1+b.2=0 := by
  constructor <;> unfold edgeGradient <;> grind

theorem terminalGradient_incidence (a : Sample) (hy : a.1≠0) :
    (terminalGradient a).1/2+(terminalGradient a).2*a.1+a.2=0 := by
  unfold terminalGradient
  grind

theorem firstGradient_incidence (a : Sample) (ps : List Sample) (ho : YOrder a ps) :
    (firstGradient a ps).1/2+(firstGradient a ps).2*a.1+a.2=0 := by
  cases ps with
  | nil => exact terminalGradient_incidence a (by have h := yorder_positive a [] ho; grind)
  | cons b ps => exact (edgeGradient_incidence a b (by have h := ho.1; grind)).1

/-- Two independently chosen planes through the supplied source sample have
that very sample as their reference intersection. -/
theorem referencePoint_unique (g h : Gradient) (p : Sample)
    (hg : g.1/2+g.2*p.1+p.2=0) (hh : h.1/2+h.2*p.1+p.2=0) (hd : g.2≠h.2) :
    referencePoint g.1 g.2 h.1 h.2=samplePoint p := by
  apply q3_ext <;> unfold referencePoint samplePoint <;> grind

theorem adjacent_referencePoint (a b : Sample) (ps : List Sample)
    (ho : YOrder a (b::ps))
    (hs : (edgeGradient a b).2≠(firstGradient b ps).2) :
    referencePoint (edgeGradient a b).1 (edgeGradient a b).2
      (firstGradient b ps).1 (firstGradient b ps).2=samplePoint b :=
  referencePoint_unique _ _ b (edgeGradient_incidence a b (by have h := ho.1; grind)).2
    (firstGradient_incidence b ps ho.2) hs

theorem terminal_x_zero (a : Sample) (ps : List Sample) :
    (terminal (firstGradient a ps) (tailGradients a ps)).1=0 := by
  induction ps generalizing a with
  | nil => rfl
  | cons b ps ih =>
    change (terminal (edgeGradient a b) (referenceGradients b ps)).1=0
    rewrite [referenceGradients_decomposition]
    exact ih b

/-- Exact reference order of the literal fan follows from input sample order
and the adjacent-slope separation checked by reference_gradients. -/
theorem reference_order (a : Sample) (ps : List Sample)
    (ho : YOrder a ps) (hs : Separated (firstGradient a ps) (tailGradients a ps)) :
    ReferenceOrder a.1 (firstGradient a ps) (tailGradients a ps) := by
  induction ps generalizing a with
  | nil => exact ho
  | cons b ps ih =>
    change Separated (edgeGradient a b) (referenceGradients b ps) at hs
    rewrite [referenceGradients_decomposition] at hs
    rcases hs with ⟨hadj,hsep⟩
    have hp := adjacent_referencePoint a b ps ho hadj
    change ReferenceOrder a.1 (edgeGradient a b) (referenceGradients b ps)
    rewrite [referenceGradients_decomposition]
    change (edgeGradient a b).2≠(firstGradient b ps).2 ∧
      (referencePoint (edgeGradient a b).1 (edgeGradient a b).2
        (firstGradient b ps).1 (firstGradient b ps).2).y<a.1 ∧ _
    rewrite [hp]
    exact ⟨hadj,ho.1,ih b ho.2 hsep⟩

def adjacentPoints (g : Gradient) : List Gradient → List Q3
  | [] => []
  | h::hs => referencePoint g.1 g.2 h.1 h.2::adjacentPoints h hs

/-- All reference source coordinates are reproduced in their actual order;
the local two-plane solve never substitutes earlier rational point outputs. -/
theorem adjacent_points_recovered (a : Sample) (ps : List Sample)
    (ho : YOrder a ps) (hs : Separated (firstGradient a ps) (tailGradients a ps)) :
    adjacentPoints (firstGradient a ps) (tailGradients a ps)=ps.map samplePoint := by
  induction ps generalizing a with
  | nil => rfl
  | cons b ps ih =>
    change Separated (edgeGradient a b) (referenceGradients b ps) at hs
    rewrite [referenceGradients_decomposition] at hs
    rcases hs with ⟨hadj,hsep⟩
    change adjacentPoints (edgeGradient a b) (referenceGradients b ps)=_
    rewrite [referenceGradients_decomposition]
    simp only [adjacentPoints,List.map_cons,adjacent_referencePoint a b ps ho hadj,ih b ho.2 hsep]

theorem initial_boundary (y : Rat) (ps : List Sample) (ho : YOrder (y,0) ps) :
    (firstGradient (y,0) ps).1/2+(firstGradient (y,0) ps).2*y=0 := by
  have h := firstGradient_incidence (y,0) ps ho
  grind

/-- Actual gradient generation discharges all abstract fan scalar conditions
except the explicitly separated reference slopes. -/
theorem generated_fan_certificate (y : Rat) (ps : List Sample)
    (ho : YOrder (y,0) ps)
    (hs : Separated (firstGradient (y,0) ps) (tailGradients (y,0) ps)) :
    ∃ cert, checkBody (fan (flatRoot y) (firstGradient (y,0) ps) (tailGradients (y,0) ps))=some cert ∧
      SemanticBounds (fan (flatRoot y) (firstGradient (y,0) ps) (tailGradients (y,0) ps)) cert :=
  flat_fan_certificate y _ _ (reference_order (y,0) ps ho hs) (initial_boundary y ps ho)
    (terminal_x_zero (y,0) ps)

end ConvexUnfolding.SectionC.SourceReferenceGradients
