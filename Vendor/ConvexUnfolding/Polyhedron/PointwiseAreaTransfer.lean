module

public import ConvexUnfolding.Polyhedron.PointwiseSpatialArea
public import ConvexUnfolding.Input.SupportingFaces

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The literal rational area is the unique nonnegative spatial area over every
ordered field, so uniqueness does not restrict candidate areas to rationals. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.PointwiseAreaTransfer
open Lean.Grind Std
open ConvexUnfolding.RationalArea
open ConvexUnfolding.RationalTriangleTransfer
open ConvexUnfolding.SupportingFaces (Point3 dot)
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionC.LiteralBodyCertificate
open ConvexUnfolding.SectionC.PointwiseEvaluation
open ConvexUnfolding.SectionC.PointwiseSpatialArea
open ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionC.StellarHistoryJet (Step)

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

 def physicalVertex (s : Rat) (p : Q3) : Point3 K :=
  ⟨embed p.x,embed p.y,embed s*embed p.z⟩

def vectorSub (p q : Point3 K) : Point3 K := ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩
def vectorCross (p q : Point3 K) : Point3 K :=
  ⟨p.y*q.z-p.z*q.y,p.z*q.x-p.x*q.z,p.x*q.y-p.y*q.x⟩

def crossSquare (s : Rat) (f : EFacet) : K :=
  let F := f.value (s*s)
  let v := vectorCross (vectorSub (physicalVertex s F.p1) (physicalVertex s F.p0))
    (vectorSub (physicalVertex s F.p2) (physicalVertex s F.p0))
  dot v v

def IsFieldSpatialArea (s : Rat) (f : EFacet) (A : K) : Prop :=
  0≤A ∧ (2*A)*(2*A)=crossSquare s f

theorem crossSquare_embedding (s : Rat) (f : EFacet) :
    crossSquare (K:=K) s f=embed
      (sq3 (cross3 (physicalPoint s (sub3 (f.value (s*s)).p1 (f.value (s*s)).p0))
        (physicalPoint s (sub3 (f.value (s*s)).p2 (f.value (s*s)).p0)))) := by
  unfold crossSquare vectorCross vectorSub physicalVertex dot sq3 cross3 physicalPoint sub3 dot3
  simp only [embed_add,embed_mul,embed_sub]
  grind

theorem embed_two : embed (K:=K) (2:Rat)=2 := (Field.NormNum.ofNat_eq 2).symm

/-- The actual rational area witness remains the unique nonnegative square
root witness after field extension, including irrational candidate values. -/
theorem spatial_area_transfer (s : Rat) (f : EFacet) (q : Rat)
    (hq : 0<q) (ha : IsSpatialArea s f q) :
    0<embed (K:=K) q ∧ IsFieldSpatialArea s f (embed (K:=K) q) ∧
      ∀ A : K, IsFieldSpatialArea s f A → A=embed q := by
  have hpos : 0<embed (K:=K) q := (embed_positive q).mpr hq
  have hsq := congrArg (fun x : Rat => embed (K:=K) x) ha.2
  simp only [embed_mul,embed_two] at hsq
  rw [← crossSquare_embedding] at hsq
  refine ⟨hpos,⟨?_,hsq⟩,?_⟩
  · grind
  · intro A hA
    have hp : (2*A-2*embed (K:=K) q)*(2*A+2*embed q)=0 := by
      have h := hA.2
      grind
    rcases Field.of_mul_eq_zero hp with he | he
    · grind
    · have hnonnegative := hA.1
      grind

/-- Actual literal-history spatial area over an arbitrary ordered field.
The partial arithmetic and common-domain facts are proved over Rat; this
endpoint transports their geometric area witness without a density premise. -/
theorem literal_history_field_spatial_area (s : Rat) (fs : List EFacet) (ss : List Step)
    (out : List EFacet) (cert : Certificate)
    (hf : ∀ f, f∈fs → PointwiseStellarAlgebra.Good s (f.value (s*s)))
    (ho : history fs ss=some out) (hc : checkBody out=some cert)
    (hu : InDomain cert.domain (s*s)) :
    ∀ f, f∈out →
      0<embed (K:=K) (value (s*s) (physicalArea f)) ∧
      IsFieldSpatialArea s f (embed (K:=K) (value (s*s) (physicalArea f))) ∧
      ∀ A : K, IsFieldSpatialArea s f A → A=embed (value (s*s) (physicalArea f)) := by
  intro f hfm
  have h := literal_history_spatial_area s fs ss out cert hf ho hc hu f hfm
  exact spatial_area_transfer s f _ h.2.2.1 h.2.2.2.1

end ConvexUnfolding.SectionC.PointwiseAreaTransfer
