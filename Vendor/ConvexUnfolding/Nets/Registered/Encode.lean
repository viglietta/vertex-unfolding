module

public import ConvexUnfolding.Nets.Body.Interface
public import ConvexUnfolding.Input.BinaryParserSyntax
public import ConvexUnfolding.Formula.CNSEncoding

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The CUN-v1 target encoder (Python `convex_unfolding.encode`)

Module `ConvexUnfolding.Nets.Registered.Encode`.

What is proved:
* `encodeData_spec : Interface.EncodeSpec encodeData`, i.e. the unchanged
  `BinaryTarget.parse` reads back every record whose rational codes are canonical;
* `encodeData_pointCode` style corollaries: every `PhysicalBody.data` record is read back
  (`parse_physicalBody`);
* exact length formulas for the encoder pieces (`encodeRat_length`, ...), used for size
  accounting by the registered encoder.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI.Interface

/-- Python `rat_bits` on a code: sign, `nat_bits(|num|)`, `nat_bits(den-1)`. -/
def encodeRat (q : RationalCode) : W :=
  q.negative :: (BinarySource.encodeNat q.numerator ++ BinarySource.encodeNat q.denominatorMinusOne)

/-- Three consecutive rational coordinates. -/
def encodeVertex (v : VertexCode) : W := encodeRat v.x ++ encodeRat v.y ++ encodeRat v.z

/-- Three vertex indices and one rational area. -/
def encodeFace (f : FaceCode) : W :=
  BinarySource.encodeNat f.a ++ BinarySource.encodeNat f.b ++ BinarySource.encodeNat f.c ++
    encodeRat f.area

/-- Python `encode`: MAGIC, nat(#vertices), 3 rationals per vertex, nat(#faces),
three indices and one rational per face, in list order. -/
def encodeData (d : Data) : W :=
  BinaryTarget.magic ++ BinarySource.encodeNat d.vertices.length ++ d.vertices.flatMap encodeVertex ++
    BinarySource.encodeNat d.faces.length ++ d.faces.flatMap encodeFace

theorem rat_syntax (q : RationalCode) (hq : q.Canonical) (tail : W) :
    RatSyntax q (encodeRat q ++ tail) tail := by
  refine ⟨BinarySource.encodeNat q.numerator ++ BinarySource.encodeNat q.denominatorMinusOne ++ tail,
    BinarySource.encodeNat q.denominatorMinusOne ++ tail, ?_, ?_, ?_, hq⟩
  · simp [encodeRat, List.append_assoc]
  · simpa [List.append_assoc] using
      BinarySource.encodeNat_syntax q.numerator (BinarySource.encodeNat q.denominatorMinusOne ++ tail)
  · exact BinarySource.encodeNat_syntax q.denominatorMinusOne tail

theorem vertex_syntax (v : VertexCode) (h : v.x.Canonical ∧ v.y.Canonical ∧ v.z.Canonical)
    (tail : W) : VertexSyntax v (encodeVertex v ++ tail) tail := by
  refine ⟨encodeRat v.y ++ encodeRat v.z ++ tail, encodeRat v.z ++ tail, ?_, ?_, ?_⟩
  · simpa [encodeVertex, List.append_assoc] using
      rat_syntax v.x h.1 (encodeRat v.y ++ encodeRat v.z ++ tail)
  · simpa [List.append_assoc] using rat_syntax v.y h.2.1 (encodeRat v.z ++ tail)
  · exact rat_syntax v.z h.2.2 tail

theorem face_syntax (f : FaceCode) (h : f.area.Canonical) (tail : W) :
    FaceSyntax f (encodeFace f ++ tail) tail := by
  refine ⟨BinarySource.encodeNat f.b ++ BinarySource.encodeNat f.c ++ encodeRat f.area ++ tail,
    BinarySource.encodeNat f.c ++ encodeRat f.area ++ tail, encodeRat f.area ++ tail, ?_, ?_, ?_, ?_⟩
  · simpa [encodeFace, List.append_assoc] using
      BinarySource.encodeNat_syntax f.a
        (BinarySource.encodeNat f.b ++ BinarySource.encodeNat f.c ++ encodeRat f.area ++ tail)
  · simpa [List.append_assoc] using
      BinarySource.encodeNat_syntax f.b (BinarySource.encodeNat f.c ++ encodeRat f.area ++ tail)
  · simpa [List.append_assoc] using BinarySource.encodeNat_syntax f.c (encodeRat f.area ++ tail)
  · exact rat_syntax f.area h tail

theorem vertices_syntax (vs : List VertexCode)
    (h : ∀ v ∈ vs, v.x.Canonical ∧ v.y.Canonical ∧ v.z.Canonical) (tail : W) :
    SequenceSyntax VertexSyntax vs (vs.flatMap encodeVertex ++ tail) tail := by
  induction vs with
  | nil => exact SequenceSyntax.nil _
  | cons v vs ih =>
    have hv := vertex_syntax v (h v (by simp)) (vs.flatMap encodeVertex ++ tail)
    have hr := ih (fun w hw => h w (by simp [hw]))
    simpa [List.flatMap_cons, List.append_assoc] using SequenceSyntax.cons hv hr

theorem faces_syntax (fs : List FaceCode) (h : ∀ f ∈ fs, f.area.Canonical) (tail : W) :
    SequenceSyntax FaceSyntax fs (fs.flatMap encodeFace ++ tail) tail := by
  induction fs with
  | nil => exact SequenceSyntax.nil _
  | cons f fs ih =>
    have hf := face_syntax f (h f (by simp)) (fs.flatMap encodeFace ++ tail)
    have hr := ih (fun g hg => h g (by simp [hg]))
    simpa [List.flatMap_cons, List.append_assoc] using SequenceSyntax.cons hf hr

theorem encodeData_syntax (d : Data) (h : DataCanonical d) : CUNSyntax d (encodeData d) := by
  refine ⟨BinarySource.encodeNat d.vertices.length ++ d.vertices.flatMap encodeVertex ++
      BinarySource.encodeNat d.faces.length ++ d.faces.flatMap encodeFace,
    d.vertices.flatMap encodeVertex ++ BinarySource.encodeNat d.faces.length ++
      d.faces.flatMap encodeFace,
    BinarySource.encodeNat d.faces.length ++ d.faces.flatMap encodeFace,
    d.faces.flatMap encodeFace, ?_, ?_, ?_, ?_, ?_⟩
  · simp [encodeData, List.append_assoc]
  · simpa [List.append_assoc] using
      BinarySource.encodeNat_syntax d.vertices.length
        (d.vertices.flatMap encodeVertex ++ BinarySource.encodeNat d.faces.length ++
          d.faces.flatMap encodeFace)
  · simpa [List.append_assoc] using
      vertices_syntax d.vertices h.1
        (BinarySource.encodeNat d.faces.length ++ d.faces.flatMap encodeFace)
  · exact BinarySource.encodeNat_syntax d.faces.length (d.faces.flatMap encodeFace)
  · simpa using faces_syntax d.faces h.2 []

/-- **Encoder specification**: the unchanged CUN-v1 parser
returns exactly the encoded record, for every record whose rational codes are canonical. -/
theorem encodeData_spec : EncodeSpec encodeData :=
  fun d h => (parse_iff_syntax _ _).mpr (encodeData_syntax d h)

/-- Every physical-body record is read back by the parser. -/
theorem parse_physicalBody (b : PhysicalBody) : BinaryTarget.parse (encodeData b.data)=some b.data :=
  encodeData_spec _ (PhysicalBody.data_canonical b)

/-! ## Length accounting -/

theorem encodeRat_length (q : RationalCode) :
    (encodeRat q).length=1+(BinarySource.encodeNat q.numerator).length+
      (BinarySource.encodeNat q.denominatorMinusOne).length := by
  simp [encodeRat]; omega

theorem encodeVertex_length (v : VertexCode) :
    (encodeVertex v).length=(encodeRat v.x).length+(encodeRat v.y).length+(encodeRat v.z).length := by
  simp [encodeVertex]; omega

theorem encodeFace_length (f : FaceCode) :
    (encodeFace f).length=(BinarySource.encodeNat f.a).length+(BinarySource.encodeNat f.b).length+
      (BinarySource.encodeNat f.c).length+(encodeRat f.area).length := by
  simp [encodeFace]; omega

end ConvexUnfolding.SectionI.Reg
