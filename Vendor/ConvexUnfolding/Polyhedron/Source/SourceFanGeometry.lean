module

public import ConvexUnfolding.Polyhedron.Source.SourcePlaneSafety
public import ConvexUnfolding.Polyhedron.Seed.MacroSeedSafety

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Literal ordered left/right source faces. Each vertex is the
intersection of exactly two independent planes. The complete fan proof
derives every division's regularity from the actual final certificate. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceFanGeometry
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open DividedDifference ExprSafety PointwiseEvaluation LiteralStellarBirth
  SourcePlaneLiteral LiteralBodyCertificate AnalyticCircuit PointwiseSpatialArea

abbrev Gradient := Rat×Rat

def root0 : E3 := ⟨0,0,0⟩
def root1 : E3 := ⟨1,0,0⟩
def reflectX (n : E3) : E3 := ⟨-n.x,n.y,n.z⟩
def reflectXValue (n : Q3) : Q3 := ⟨-n.x,n.y,n.z⟩

def left (previous current n : E3) : EFacet := ⟨previous,root0,current,n⟩
def right (previous current n : E3) : EFacet := ⟨root1,previous,current,reflectX n⟩
def base (previous n : E3) : EFacet := ⟨root0,root1,previous,n⟩

/-- Ordered children match the literal reference source-face list. -/
def fan (previous : E3) (g : Gradient) : List Gradient → List EFacet
  | [] => [base previous (normal g.1 g.2)]
  | h::hs =>
      let p := sourcePoint g.1 g.2 h.1 h.2
      left previous p (normal g.1 g.2)::right previous p (normal g.1 g.2)::fan p h hs

def terminal (g : Gradient) : List Gradient → Gradient
  | [] => g
  | h::hs => terminal h hs

theorem fan_length (previous : E3) (g : Gradient) (gs : List Gradient) :
    (fan previous g gs).length=2*gs.length+1 := by
  induction gs generalizing previous g with
  | nil => rfl
  | cons h hs ih => simp only [fan,List.length_cons,ih]; omega

theorem root0_value (u : Rat) : root0.value u=⟨0,0,0⟩ := rfl
theorem root1_value (u : Rat) : root1.value u=⟨1,0,0⟩ := rfl
theorem reflectX_value (u : Rat) (n : E3) :
    (reflectX n).value u=reflectXValue (n.value u) := rfl

theorem reflectX_unit (s : Rat) (n : Q3)
    (hu : sq3 (physicalNormal s n)=1) :
    sq3 (physicalNormal s (reflectXValue n))=1 := by
  unfold sq3 dot3 physicalNormal reflectXValue at *
  grind

theorem left_good (s : Rat) (p q n : Q3)
    (hu : sq3 (physicalNormal s n)=1)
    (hp : dot3 p n=0) (hq : dot3 q n=0) (hz : n.z≠0) :
    PointwiseStellarAlgebra.Good s ⟨p,⟨0,0,0⟩,q,n⟩ := by
  refine ⟨hu,?_,?_,hz⟩ <;> unfold dot3 sub3 at * <;> grind

theorem right_good (s : Rat) (p q n : Q3)
    (hu : sq3 (physicalNormal s n)=1)
    (hx : p.x=1/2) (hy : q.x=1/2)
    (hp : dot3 p n=0) (hq : dot3 q n=0) (hz : n.z≠0) :
    PointwiseStellarAlgebra.Good s ⟨⟨1,0,0⟩,p,q,reflectXValue n⟩ := by
  refine ⟨reflectX_unit s n hu,?_,?_,hz⟩ <;>
    unfold dot3 sub3 reflectXValue at * <;> grind

theorem base_good (s : Rat) (p n : Q3)
    (hu : sq3 (physicalNormal s n)=1)
    (hx : n.x=0) (hp : dot3 p n=0) (hz : n.z≠0) :
    PointwiseStellarAlgebra.Good s ⟨⟨0,0,0⟩,⟨1,0,0⟩,p,n⟩ := by
  refine ⟨hu,?_,?_,hz⟩ <;> unfold dot3 sub3 at * <;> grind

theorem fan_good (s : Rat) (previous : E3) (g : Gradient) (gs : List Gradient)
    (hx : (previous.value (s*s)).x=1/2)
    (hp : dot3 (previous.value (s*s)) (normalValue (s*s) g.1 g.2)=0)
    (ht : (terminal g gs).1=0)
    (hd : ∀f, f∈fan previous g gs → f.DefinedAt (s*s))
    (hz : ∀f, f∈fan previous g gs → value (s*s) f.normal.z≠0) :
    ∀f, f∈fan previous g gs → PointwiseStellarAlgebra.Good s (f.value (s*s)) := by
  induction gs generalizing previous g with
  | nil =>
    intro f hf
    have he : f=base previous (normal g.1 g.2) := by simpa only [fan,List.mem_singleton] using hf
    subst f
    have hzero : (normalValue (s*s) g.1 g.2).x=0 := by
      change g.1=0 at ht
      unfold normalValue MacroPointwisePrimitives.horizontalNormal
      rw [ht]
      grind
    have hnz := hz (base previous (normal g.1 g.2)) hf
    change value (s*s) (normal g.1 g.2).z≠0 at hnz
    change PointwiseStellarAlgebra.Good s
      ⟨root0.value (s*s),root1.value (s*s),previous.value (s*s),(normal g.1 g.2).value (s*s)⟩
    rw [root0_value,root1_value,normal_value]
    apply base_good s _ _ (normal_unit s g.1 g.2) hzero hp
    change ((normal g.1 g.2).value (s*s)).z≠0 at hnz
    rw [normal_value] at hnz
    exact hnz
  | cons h hs ih =>
    let p := sourcePoint g.1 g.2 h.1 h.2
    let n := normal g.1 g.2
    have hl : left previous p n∈fan previous g (h::hs) := by simp [fan,p,n]
    have hr : right previous p n∈fan previous g (h::hs) := by simp [fan,p,n]
    have hmem : ∀f, f∈fan p h hs → f∈fan previous g (h::hs) := by
      intro f hf
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)
    have hpd : p.DefinedAt (s*s) := (hd _ hl).2.2.1
    have hpi := sourcePoint_incidence s g.1 g.2 h.1 h.2 hpd
    have hpx : (p.value (s*s)).x=1/2 := by rw [sourcePoint_value]; rfl
    have hnz := hz _ hl
    change ((normal g.1 g.2).value (s*s)).z≠0 at hnz
    rw [normal_value] at hnz
    have htail := ih p h hpx hpi.2 ht (fun f hf => hd f (hmem f hf))
      (fun f hf => hz f (hmem f hf))
    intro f hf
    change f∈left previous p n::right previous p n::fan p h hs at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · change PointwiseStellarAlgebra.Good s
        ⟨previous.value (s*s),root0.value (s*s),p.value (s*s),(normal g.1 g.2).value (s*s)⟩
      rw [root0_value,normal_value]
      exact left_good s _ _ _ (normal_unit s g.1 g.2) hp hpi.1 hnz
    · rcases List.mem_cons.mp hf with rfl | hf
      · change PointwiseStellarAlgebra.Good s
          ⟨root1.value (s*s),previous.value (s*s),p.value (s*s),(reflectX n).value (s*s)⟩
        rw [root1_value,reflectX_value]
        change PointwiseStellarAlgebra.Good s
          ⟨⟨1,0,0⟩,previous.value (s*s),p.value (s*s),reflectXValue ((normal g.1 g.2).value (s*s))⟩
        rw [normal_value]
        exact right_good s _ _ _ (normal_unit s g.1 g.2) hx hpx hp hpi.1 hnz
      · exact htail f hf

/-- Actual final certificate data supplies all ordinary safety and vertical
normal regularity used in the full fan proof. -/
theorem checked_fan_good (s : Rat) (previous : E3) (g : Gradient) (gs : List Gradient)
    (cert : Certificate) (hc : checkBody (fan previous g gs)=some cert)
    (hu : InDomain cert.domain (s*s))
    (hx : (previous.value (s*s)).x=1/2)
    (hp : dot3 (previous.value (s*s)) (normalValue (s*s) g.1 g.2)=0)
    (ht : (terminal g gs).1=0) :
    ∀f, f∈fan previous g gs → PointwiseStellarAlgebra.Good s (f.value (s*s)) :=
  fan_good s previous g gs hx hp ht (body_defined _ cert hc _ hu)
    (MacroSeedSafety.checked_normal_nonzero _ cert hc _ hu)

/-- The fixed third source root remains in the horizontal plane. -/
def flatRoot (y : Rat) : E3 := ⟨Expr.const (1/2),Expr.const y,0⟩

theorem flatRoot_value (u y : Rat) : (flatRoot y).value u=⟨1/2,y,0⟩ := rfl

/-- The exact reference gradient constraint implies incidence at every
ordinary parameter, since both horizontal normal entries share one factor. -/
theorem flatRoot_incidence (u y gx gy : Rat) (h : gx/2+gy*y=0) :
    dot3 ((flatRoot y).value u) (normalValue u gx gy)=0 := by
  rw [flatRoot_value]
  unfold normalValue MacroPointwisePrimitives.horizontalNormal dot3
  simp only [Rat.div_def]
  grind

/-- Spatial area of every actual fan triangle follows from the same computed
certificate. Boundary conditions are explicit scalar reference constraints;
seed Good, ordinary inverse regularity, and area correctness are conclusions. -/
theorem checked_flat_fan_spatial_area (s y : Rat) (g : Gradient) (gs : List Gradient)
    (cert : Certificate) (hc : checkBody (fan (flatRoot y) g gs)=some cert)
    (hu : InDomain cert.domain (s*s)) (hfirst : g.1/2+g.2*y=0)
    (hlast : (terminal g gs).1=0) :
    ∀f, f∈fan (flatRoot y) g gs →
      PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
      (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
      0<value (s*s) (physicalArea f) ∧
      IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
      ∀A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  have hg := checked_fan_good s (flatRoot y) g gs cert hc hu rfl
    (flatRoot_incidence (s*s) y g.1 g.2 hfirst) hlast
  exact literal_history_spatial_area s (fan (flatRoot y) g gs) []
    (fan (flatRoot y) g gs) cert hg rfl hc hu

end ConvexUnfolding.SectionC.SourceFanGeometry
