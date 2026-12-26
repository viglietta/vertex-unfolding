module

public import ConvexUnfolding.Polyhedron.LiteralBodyCertificate

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Pointwise unit normals, child-plane incidence and actual rational spatial area. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.PointwiseStellarAlgebra
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities

structure Facet where
  p0 : Q3
  p1 : Q3
  p2 : Q3
  normal : Q3
  deriving Repr

def det (f : Facet) : Rat :=
  (f.p1.x-f.p0.x)*(f.p2.y-f.p0.y)-(f.p1.y-f.p0.y)*(f.p2.x-f.p0.x)
def area (f : Facet) : Rat := det f/f.normal.z

def Good (s : Rat) (f : Facet) : Prop :=
  sq3 (physicalNormal s f.normal)=1 ∧
  dot3 (sub3 f.p1 f.p0) f.normal=0 ∧
  dot3 (sub3 f.p2 f.p0) f.normal=0 ∧ f.normal.z≠0

def cycle (f : Facet) : Facet := ⟨f.p1,f.p2,f.p0,f.normal⟩

theorem cycle_good (s : Rat) (f : Facet) (hf : Good s f) : Good s (cycle f) := by
  rcases hf with ⟨hu,he,hg,hc⟩
  refine ⟨hu,?_,?_,hc⟩ <;> unfold cycle dot3 sub3 at * <;> grind

theorem cycle_area (f : Facet) : area (cycle f)=area f := by
  unfold area det cycle
  grind

/-- Tangent cross products in the scaled coordinate convention. -/
def crossScaled (u : Rat) (e n : Q3) : Q3 :=
  ⟨e.y*n.z-u*e.z*n.y,u*e.z*n.x-e.x*n.z,e.x*n.y-e.y*n.x⟩

def metricDot (u : Rat) (v w : Q3) : Rat := v.x*w.x+v.y*w.y+u*v.z*w.z

/-- Exact signed area relation behind the stellar side-plane slope. -/
theorem tangent_cross_area (u : Rat) (e g n : Q3)
    (hu : u*(n.x*n.x+n.y*n.y)+n.z*n.z=1)
    (he : dot3 e n=0) (hg : dot3 g n=0) (hc : n.z≠0) :
    metricDot u (crossScaled u e n) g= -(e.x*g.y-e.y*g.x)/n.z := by
  have hp : n.z*(metricDot u (crossScaled u e n) g)=
      -(e.x*g.y-e.y*g.x)*(u*(n.x*n.x+n.y*n.y)+n.z*n.z) := by
    unfold metricDot crossScaled dot3 at *
    grind
  rw [hu] at hp
  grind

def sideZ (u : Rat) (e n : Q3) (R T : Rat) : Rat :=
  let q := e.x*e.x+e.y*e.y+u*e.z*e.z
  let z := q*u*R*R*T*T
  (1-z)*n.z+2*u*R*T*(e.x*n.y-e.y*n.x)

def sideDen (u : Rat) (e : Q3) (R T : Rat) : Rat :=
  1+(e.x*e.x+e.y*e.y+u*e.z*e.z)*u*R*R*T*T

theorem side_denominator (s : Rat) (e : Q3) (R T : Rat) : sideDen (s*s) e R T≠0 := by
  have h := normalCircle_denominator (physicalPoint s e) (s*R*T)
  unfold sideDen physicalPoint sq3 dot3 at *
  grind

theorem side_vertical (u : Rat) (e n : Q3) (R T : Rat) :
    (stellarSide u e n R T).z=sideZ u e n R T/sideDen u e R T := rfl

theorem side_dot (u : Rat) (e g n : Q3) (R T : Rat) :
    dot3 (stellarSide u e n R T) g=
      ((1-(e.x*e.x+e.y*e.y+u*e.z*e.z)*u*R*R*T*T)*dot3 n g+
        2*R*T*metricDot u (crossScaled u e n) g)/sideDen u e R T := by
  unfold stellarSide dot3 metricDot crossScaled sideDen
  simp only [Rat.div_def]
  grind

theorem physical_unit_equation (s : Rat) (n : Q3) (hn : sq3 (physicalNormal s n)=1) :
    (s*s)*(n.x*n.x+n.y*n.y)+n.z*n.z=1 := by
  unfold sq3 physicalNormal dot3 at hn
  grind

theorem opposite_edge_incidence (s : Rat) (f : Facet) (hf : Good s f) :
    dot3 (sub3 f.p2 f.p1) f.normal=0 := by
  have h0 := hf.2.1
  have h1 := hf.2.2.1
  unfold dot3 sub3 at *
  grind

theorem physical_scaled_incidence (s : Rat) (e n : Q3) (h : dot3 e n=0) :
    dot3 (physicalPoint s e) (physicalNormal s n)=0 := by
  unfold physicalPoint physicalNormal dot3 at *
  grind

/-- Pointwise inherited-edge incidence, without excluding zero squeeze. -/
theorem side_inherited (s : Rat) (e n : Q3) (R T : Rat)
    (hn : sq3 (physicalNormal s n)=1) (he : dot3 e n=0) (hc : n.z≠0) :
    dot3 (stellarSide (s*s) e n R T) e=0 := by
  have hcross := tangent_cross_area (s*s) e e n (physical_unit_equation s n hn) he he hc
  have hsym := dot3_symm n e
  rw [side_dot]
  rw [hsym,he,hcross]
  grind

/-- Dot product from the inherited edge to the opposite parent vertex. -/
theorem side_opposite (s : Rat) (f : Facet) (R T : Rat) (hf : Good s f) :
    dot3 (stellarSide (s*s) (sub3 f.p2 f.p1) f.normal R T) (sub3 f.p0 f.p1)=
      -2*R*T*area f/sideDen (s*s) (sub3 f.p2 f.p1) R T := by
  have he := opposite_edge_incidence s f hf
  have hg : dot3 (sub3 f.p0 f.p1) f.normal=0 := by
    have h := hf.2.1
    unfold dot3 sub3 at *
    grind
  have hcross := tangent_cross_area (s*s) (sub3 f.p2 f.p1) (sub3 f.p0 f.p1) f.normal
    (physical_unit_equation s f.normal hf.1) he hg hf.2.2.2
  have hd : ((sub3 f.p2 f.p1).x*(sub3 f.p0 f.p1).y-
      (sub3 f.p2 f.p1).y*(sub3 f.p0 f.p1).x)=det f := by
    unfold sub3 det
    grind
  rw [hd] at hcross
  have hsym := dot3_symm f.normal (sub3 f.p0 f.p1)
  rw [side_dot,hsym,hg,hcross]
  unfold area
  grind

/-- Actual three inverse-slope barycentric coordinates and vertical displacement. -/
def apex (f : Facet) (l0 l1 l2 r : Rat) : Q3 :=
  ⟨l0*f.p0.x+l1*f.p1.x+l2*f.p2.x,
   l0*f.p0.y+l1*f.p1.y+l2*f.p2.y,
   l0*f.p0.z+l1*f.p1.z+l2*f.p2.z+r⟩

theorem apex_side_incidence (s : Rat) (f : Facet) (R T l0 l1 l2 r : Rat)
    (hf : Good s f) (hl : l0+l1+l2=1)
    (hplane : r*sideZ (s*s) (sub3 f.p2 f.p1) f.normal R T=2*R*T*area f*l0) :
    dot3 (sub3 (apex f l0 l1 l2 r) f.p1)
      (stellarSide (s*s) (sub3 f.p2 f.p1) f.normal R T)=0 := by
  let n := stellarSide (s*s) (sub3 f.p2 f.p1) f.normal R T
  have he := side_inherited s (sub3 f.p2 f.p1) f.normal R T hf.1
    (opposite_edge_incidence s f hf) hf.2.2.2
  have hg := side_opposite s f R T hf
  have hz := side_vertical (s*s) (sub3 f.p2 f.p1) f.normal R T
  have hlin : dot3 (sub3 (apex f l0 l1 l2 r) f.p1) n=
      l0*dot3 n (sub3 f.p0 f.p1)+l2*dot3 n (sub3 f.p2 f.p1)+r*n.z := by
    unfold dot3 sub3 apex
    grind
  change dot3 (sub3 (apex f l0 l1 l2 r) f.p1) n=0
  rw [hlin]
  change dot3 n (sub3 f.p2 f.p1)=0 at he
  change dot3 n (sub3 f.p0 f.p1)=_ at hg
  change n.z=_ at hz
  rw [he,hg,hz]
  have hd := side_denominator s (sub3 f.p2 f.p1) R T
  grind

def child (s : Rat) (f : Facet) (R T l0 l1 l2 r : Rat) : Facet :=
  ⟨f.p1,f.p2,apex f l0 l1 l2 r,stellarSide (s*s) (sub3 f.p2 f.p1) f.normal R T⟩

/-- The full pointwise child normal is unit and both actual child edges lie
in its plane. This is stronger than a first-jet assertion. -/
theorem child_good (s : Rat) (f : Facet) (R T l0 l1 l2 r : Rat)
    (hf : Good s f) (hl : l0+l1+l2=1)
    (hplane : r*sideZ (s*s) (sub3 f.p2 f.p1) f.normal R T=2*R*T*area f*l0)
    (hz : sideZ (s*s) (sub3 f.p2 f.p1) f.normal R T≠0) :
    Good s (child s f R T l0 l1 l2 r) := by
  have he := opposite_edge_incidence s f hf
  have hephys := physical_scaled_incidence s (sub3 f.p2 f.p1) f.normal he
  have hunit := stellarSide_unit s (sub3 f.p2 f.p1) f.normal R T hf.1 hephys
  have hi := side_inherited s (sub3 f.p2 f.p1) f.normal R T hf.1 he hf.2.2.2
  have hi' := dot3_symm (sub3 f.p2 f.p1) (stellarSide (s*s) (sub3 f.p2 f.p1) f.normal R T)
  refine ⟨hunit,?_,apex_side_incidence s f R T l0 l1 l2 r hf hl hplane,?_⟩
  · change dot3 (sub3 f.p2 f.p1) (stellarSide (s*s) (sub3 f.p2 f.p1) f.normal R T)=0
    rw [hi']
    exact hi
  change (stellarSide (s*s) (sub3 f.p2 f.p1) f.normal R T).z≠0
  rw [side_vertical]
  have hd := side_denominator s (sub3 f.p2 f.p1) R T
  grind

/-- A tangent plane's area vector is its unit normal times detxy/c. -/
theorem cross_eq_area_normal (s : Rat) (f : Facet) (hf : Good s f) :
    cross3 (physicalPoint s (sub3 f.p1 f.p0)) (physicalPoint s (sub3 f.p2 f.p0))=
      scale3 (area f) (physicalNormal s f.normal) := by
  have hi := hf.2.1
  have hj := hf.2.2.1
  have hc := hf.2.2.2
  apply q3_ext <;>
    unfold cross3 physicalPoint sub3 scale3 area det physicalNormal dot3 at * <;> grind

/-- Actual spatial doubled area: its positive rational value has exactly the
squared Euclidean length of the physical cross product. -/
theorem spatial_area_square (s : Rat) (f : Facet) (hf : Good s f) :
    sq3 (cross3 (physicalPoint s (sub3 f.p1 f.p0)) (physicalPoint s (sub3 f.p2 f.p0)))=
      area f*area f := by
  rw [cross_eq_area_normal s f hf,scale3_sq,hf.1]
  grind

/-- Positivity singles out the Euclidean area, not merely its square. -/
theorem spatial_area_unique (s : Rat) (f : Facet) (hf : Good s f)
    (ha : 0<area f/2) (A : Rat) (hA : 0≤A)
    (hAsq : (2*A)*(2*A)=
      sq3 (cross3 (physicalPoint s (sub3 f.p1 f.p0)) (physicalPoint s (sub3 f.p2 f.p0)))) :
    A=area f/2 := by
  rw [spatial_area_square s f hf] at hAsq
  have hz : (2*A-area f)*(2*A+area f)=0 := by grind
  rcases Field.of_mul_eq_zero hz with h | h <;> grind

end ConvexUnfolding.SectionC.PointwiseStellarAlgebra
