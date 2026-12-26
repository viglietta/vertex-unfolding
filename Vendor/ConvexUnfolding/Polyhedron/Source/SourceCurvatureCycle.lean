module

public import ConvexUnfolding.Polyhedron.Source.SourceCurvatureMargin
public import ConvexUnfolding.Polyhedron.Source.SourceRootedFan

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Literal graph-gradient and directed-neighbor curvature algebra for a source
fan. Interior sources have four faces in the directed cycle left-before,
left-after, right-after, right-before; the last source has the three-face
cycle left-before, terminal base, right-before. The global labelled mesh
must still be shown to enumerate precisely these local neighborhoods. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceCurvatureCycle
open Lean.Grind
open ConvexUnfolding.RationalArea
open SourceReferenceGradients SourceReferenceCurvature SourceFanGeometry
  SourceMassBounds SourceMomentBounds SourceCurvatureMargin SourceRootedFan
  SourceConstructor SourcePlacement SourcePlacementInputs SourceFinitePrecision

def det2 (a b : Gradient) : Rat := a.1*b.2-a.2*b.1

/-- Exact operation order of gradient(p,h,(a,b,c)) in the inherited reference
constructor, with a Q3 storing the projected point and its reference height. -/
def graphGradient (a b c : Q3) : Gradient :=
  let ux := b.x-a.x
  let uy := b.y-a.y
  let vx := c.x-a.x
  let vy := c.y-a.y
  let d := ux*vy-uy*vx
  let x := b.z-a.z
  let y := c.z-a.z
  ((x*vy-y*uy)/d,(ux*y-vx*x)/d)

def origin : Q3 := ⟨0,0,0⟩
def port : Q3 := ⟨1,0,0⟩
def leftGradient (g : Gradient) : Gradient := (-g.1,-g.2)
def rightGradient (g : Gradient) : Gradient := (g.1,-g.2)

theorem graph_left (a b : Sample) (hab : a.1≠b.1) :
    graphGradient (samplePoint a) origin (samplePoint b)=leftGradient (edgeGradient a b) := by
  apply Prod.ext <;> unfold graphGradient samplePoint origin leftGradient edgeGradient <;> dsimp only <;> grind

theorem graph_right (a b : Sample) (hab : a.1≠b.1) :
    graphGradient port (samplePoint a) (samplePoint b)=rightGradient (edgeGradient a b) := by
  apply Prod.ext <;> unfold graphGradient samplePoint port rightGradient edgeGradient <;> dsimp only <;> grind

theorem graph_base (b : Sample) :
    graphGradient origin port (samplePoint b)=leftGradient (terminalGradient b) := by
  apply Prod.ext <;> unfold graphGradient samplePoint origin port leftGradient terminalGradient <;> dsimp only <;> grind

def fourCycle (g h : Gradient) : Rat :=
  det2 (leftGradient g) (leftGradient h)/2+
    det2 (leftGradient h) (rightGradient h)/2+
    det2 (rightGradient h) (rightGradient g)/2+
    det2 (rightGradient g) (leftGradient g)/2

def threeCycle (g h : Gradient) : Rat :=
  det2 (leftGradient g) (leftGradient h)/2+
    det2 (leftGradient h) (rightGradient g)/2+
    det2 (rightGradient g) (leftGradient g)/2

theorem fourCycle_polynomial (g h : Gradient) :
    fourCycle g h= -(g.1+h.1)*(g.2-h.2) := by
  unfold fourCycle det2 leftGradient rightGradient
  grind

theorem threeCycle_eq_four (g h : Gradient) (hx : h.1=0) :
    threeCycle g h=fourCycle g h := by
  unfold threeCycle fourCycle det2 leftGradient rightGradient
  rw [hx]
  grind

/-- Incidence of the two adjacent planes through the same source converts
the literal signed gradient-cycle area to the squared-gradient difference. -/
theorem fourCycle_gradient (g h : Gradient) (b : Sample) (hy : b.1≠0)
    (hg : g.1/2+g.2*b.1+b.2=0) (hh : h.1/2+h.2*b.1+b.2=0) :
    fourCycle g h=(g.1*g.1-h.1*h.1)/(2*b.1) := by
  rw [fourCycle_polynomial]
  grind

/-- The summands use the actual graph-gradient interpreter on the four
literal face triples, in the inherited directed-edge lookup order. -/
def interiorCycle (a b c : Sample) : Rat :=
  let beforeL := graphGradient (samplePoint a) origin (samplePoint b)
  let afterL := graphGradient (samplePoint b) origin (samplePoint c)
  let afterR := graphGradient port (samplePoint b) (samplePoint c)
  let beforeR := graphGradient port (samplePoint a) (samplePoint b)
  det2 beforeL afterL/2+det2 afterL afterR/2+det2 afterR beforeR/2+det2 beforeR beforeL/2

def terminalCycle (a b : Sample) : Rat :=
  let beforeL := graphGradient (samplePoint a) origin (samplePoint b)
  let terminal := graphGradient origin port (samplePoint b)
  let beforeR := graphGradient port (samplePoint a) (samplePoint b)
  det2 beforeL terminal/2+det2 terminal beforeR/2+det2 beforeR beforeL/2

theorem interiorCycle_gradient (a b c : Sample) (hab : a.1≠b.1) (hbc : b.1≠c.1) :
    interiorCycle a b c=fourCycle (edgeGradient a b) (edgeGradient b c) := by
  unfold interiorCycle
  rw [graph_left a b hab,graph_left b c hbc,graph_right b c hbc,graph_right a b hab]
  rfl

theorem terminalCycle_gradient (a b : Sample) (hab : a.1≠b.1) :
    terminalCycle a b=threeCycle (edgeGradient a b) (terminalGradient b) := by
  unfold terminalCycle
  rw [graph_left a b hab,graph_base b,graph_right a b hab]
  rfl

theorem interiorCycle_curvature (a b c : Sample) (cs : List Sample)
    (ha : a.1≠0) (hb : b.1≠0) (hc : c.1≠0)
    (hab : a.1≠b.1) (hbc : b.1≠c.1) :
    interiorCycle a b c=curvatureAt a b (c::cs) := by
  rw [interiorCycle_gradient a b c hab hbc,
    fourCycle_gradient (edgeGradient a b) (edgeGradient b c) b hb
      (edgeGradient_incidence a b hab).2 (edgeGradient_incidence b c hbc).1,
    curvatureAt_gradient a b c cs ha hb hc hab hbc]

theorem terminalCycle_curvature (a b : Sample) (ha : a.1≠0) (hb : b.1≠0) (hab : a.1≠b.1) :
    terminalCycle a b=curvatureAt a b [] := by
  rw [terminalCycle_gradient a b hab,threeCycle_eq_four _ _ rfl,
    fourCycle_gradient (edgeGradient a b) (terminalGradient b) b hb
      (edgeGradient_incidence a b hab).2 (terminalGradient_incidence b hb)]
  change ((edgeGradient a b).1*(edgeGradient a b).1-0*0)/(2*b.1)=initialCurvature a b
  rw [initialCurvature_gradient a b ha hb hab]
  grind

def curvatureCycle (a b : Sample) : List Sample → Rat
  | [] => terminalCycle a b
  | c::_ => interiorCycle a b c

def sourceCycles (a : Sample) : List Sample → List Rat
  | [] => []
  | b::bs => curvatureCycle a b bs::sourceCycles b bs

theorem curvatureCycle_eq (a b : Sample) (bs : List Sample) (ho : YOrder a (b::bs)) :
    curvatureCycle a b bs=curvatureAt a b bs := by
  have hay := yorder_positive a (b::bs) ho
  have hby := yorder_positive b bs ho.2
  have ha : a.1≠0 := by grind
  have hb : b.1≠0 := by grind
  have hab : a.1≠b.1 := by have h := ho.1; grind
  cases bs with
  | nil => exact terminalCycle_curvature a b ha hb hab
  | cons c cs =>
    have hcy := yorder_positive c cs ho.2.2
    have hc : c.1≠0 := by grind
    have hbc : b.1≠c.1 := by have h := ho.2.1; grind
    exact interiorCycle_curvature a b c cs ha hb hc hab hbc

theorem sourceCycles_eq (a : Sample) (bs : List Sample) (ho : YOrder a bs) :
    sourceCycles a bs=heightCurvatures a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [sourceCycles,heightCurvatures,curvatureCycle_eq a b bs ho,ih b ho.2]

def cycleMoment (center : Rat) (a : Sample) : List Sample → Rat
  | [] => 0
  | b::bs => curvatureCycle a b bs*(b.1-center).abs+cycleMoment center b bs

theorem cycleMoment_eq (center : Rat) (a : Sample) (bs : List Sample) (ho : YOrder a bs) :
    cycleMoment center a bs=heightMoment center a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [cycleMoment,heightMoment,curvatureCycle_eq a b bs ho,ih b ho.2]

/-- The literal directed local cycles of every actual reference-height
source have exactly the compiled curvature list, uniformly in source count. -/
theorem actual_source_cycles (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (bits : Nat) :
    sourceCycles (rootY,0) (sourceHeights T L weights bits)=
      compiledCurvatures rootY bits (sourceTargets T L weights) := by
  rw [sourceCycles_eq _ _ (actual_heights_order T L weights hN hT bits)]
  exact heightCurvatures_compiled (rootY,0) bits (sourceTargets T L weights)

theorem actual_source_cycles_lower (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    ∀k, k∈sourceCycles (rootY,0) (sourceHeights T L weights (initialBits T weights.length L)) →
      halfMass T<k := by
  rw [sourceCycles_eq _ _ (actual_heights_order T L weights hN hT _)]
  exact source_curvature_lower T L weights hN hT hw hs

theorem actual_source_cycles_mass (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hs : weights.sum=3*T) :
    (sourceCycles (rootY,0) (sourceHeights T L weights (initialBits T weights.length L))).sum<4*nu := by
  rw [sourceCycles_eq _ _ (actual_heights_order T L weights hN hT _)]
  exact source_height_total_mass T L weights hN hT hs

theorem actual_source_cycles_moment (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    0≤cycleMoment centerY (rootY,0) (sourceHeights T L weights (initialBits T weights.length L)) ∧
      cycleMoment centerY (rootY,0) (sourceHeights T L weights (initialBits T weights.length L))<
        momentBudget T L := by
  rw [cycleMoment_eq _ _ _ (actual_heights_order T L weights hN hT _)]
  exact source_height_moment T L weights hN hT hw hs

end ConvexUnfolding.SectionC.SourceCurvatureCycle
