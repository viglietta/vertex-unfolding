module

public import ConvexUnfolding.Formula.CNSCounting
public import ConvexUnfolding.Polyhedron.Source.SourceConstructor
public import ConvexUnfolding.Polyhedron.Source.SourcePrecisionBudget

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Actual CNS input through the unchanged balanced/simple-triple
compiler to the literal source-plane patch. This is the source patch only;
global body gluing, hull support and counting fibers remain separate. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.BinarySourceFan
open Lean.Grind
open Complexity.SAT
open SourcePlacement SourcePlacementInputs SourceFinitePrecision SourcePrecisionBudget
  SourceConstructor LiteralBodyCertificate AnalyticCircuit PointwiseSpatialArea PointwiseEvaluation
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)

structure Output where
  compiled : BinarySource.Compiled
  precision : Nat
  certificate : Certificate

/-- A data-only composition of the actual parser/compiler and source patch.
Malformed CNS words produce none before any geometric expression is built. -/
def construct (bits : Word) (compression : Nat) : Option Output := do
  let c ← BinarySource.compile bits
  let result ← SourceConstructor.construct c.target compression c.weights
  return ⟨c,result.1,result.2⟩

theorem malformed_rejected (bits : Word) (compression : Nat)
    (h : BinarySource.parse bits=none) : construct bits compression=none := by
  simp [construct,BinarySource.compile,h]

theorem compiler_valid_input (bits : Word) (c : BinarySource.Compiled)
    (hc : BinarySource.compile bits=some c) :
    SourceConstructor.inputValid c.target c.weights=true := by
  obtain ⟨hr,hlen,hw,hs,hT,_⟩ := BinarySource.compiled_contract bits c hc
  exact SourceConstructor.valid_input_checked c.target c.weights (by omega) hT hw hs

theorem compiler_initial_search (bits : Word) (compression : Nat) (c : BinarySource.Compiled)
    (hc : BinarySource.compile bits=some c) :
    sourceSearch c.target compression c.weights=
      some (initialBits c.target c.weights.length compression) := by
  obtain ⟨hr,hlen,hw,hs,hT,_⟩ := BinarySource.compiled_contract bits c hc
  exact precisionSearch_initial c.target compression c.weights (by omega) hT hs hw

/-- Every successful actual CNS compilation has an actual source patch at
the literal initial precision, with no added validity/rounding/geometry premise. -/
theorem compiled_source_patch_spatial (bits : Word) (compression : Nat) (c : BinarySource.Compiled)
    (hc : BinarySource.compile bits=some c) :
    let p := initialBits c.target c.weights.length compression
    ∃ cert, construct bits compression=some ⟨c,p,cert⟩ ∧
      (sourceFan c.target compression c.weights p).length=2*c.weights.length+1 ∧
      (∀r, r∈sourceReliefs c.target compression c.weights p → 0<r.2) ∧
      checkBody (sourceFan c.target compression c.weights p)=some cert ∧
      SemanticBounds (sourceFan c.target compression c.weights p) cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        ∀ f, f∈sourceFan c.target compression c.weights p →
          PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
          (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
          0<value (s*s) (physicalArea f) ∧
          IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
          ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  obtain ⟨hr,hlen,hw,hs,hT,_⟩ := BinarySource.compiled_contract bits c hc
  obtain ⟨p,cert,hbuild,hsearch,hcount,hpositive,hcheck,hsem,harea⟩ :=
    source_constructor_spatial c.target compression c.weights (by omega) hT hw hs
  have hfirst := compiler_initial_search bits compression c hc
  have hp : p=initialBits c.target c.weights.length compression :=
    Option.some.inj (hsearch.symm.trans hfirst)
  subst p
  refine ⟨cert,?_,hcount,hpositive,hcheck,hsem,harea⟩
  simp [construct,hc,hbuild]

theorem parsed_source_patch_spatial (bits : Word) (compression : Nat) (s : BinarySource.Source)
    (hs : BinarySource.parse bits=some s) :
    ∃ out, construct bits compression=some out ∧ out.compiled=BinarySource.compileSource s ∧
      out.precision=initialBits out.compiled.target out.compiled.weights.length compression ∧
      checkBody (sourceFan out.compiled.target compression out.compiled.weights out.precision)=
        some out.certificate := by
  have hc : BinarySource.compile bits=some (BinarySource.compileSource s) := by
    simp [BinarySource.compile,hs]
  obtain ⟨cert,hout,_,_,hcheck,_,_⟩ := compiled_source_patch_spatial bits compression _ hc
  exact ⟨⟨BinarySource.compileSource s,_,cert⟩,hout,rfl,rfl,hcheck⟩

/-- The number of actual source triangles is linear in the actual binary
source word length, including all auxiliary and padding sources. -/
theorem source_patch_face_bound (bits : Word) (compression precision : Nat)
    (c : BinarySource.Compiled) (hc : BinarySource.compile bits=some c) :
    (sourceFan c.target compression c.weights precision).length≤24*bits.length+1 := by
  have hn := (BinarySource.compiled_triple_bound bits c hc).2
  rw [sourceFan_length]
  omega

/-- The source rounding precision is also linear in CNS input length and the
chosen compression exponent. This statement does not bound expression or
normalizer runtime; those require their own registered-machine proofs. -/
theorem source_precision_binary_bound (bits : Word) (compression : Nat)
    (c : BinarySource.Compiled) (hc : BinarySource.compile bits=some c) :
    initialBits c.target c.weights.length compression≤2056+288*bits.length+8*compression := by
  obtain ⟨hr,hlen,_,_,hT,hbound⟩ := BinarySource.compiled_contract bits c hc
  have hN : 0<c.weights.length := by omega
  have hpow : (4:Nat)^c.weights.length=2^(2*c.weights.length) := by
    rw [Nat.pow_mul]
  have hlog : c.target.log2<2*c.weights.length :=
    (Nat.log2_lt (by omega)).mpr (by rw [←hpow]; exact hbound)
  have hsize := Nat.log2_le_self c.weights.length
  have hn := (BinarySource.compiled_triple_bound bits c hc).2
  unfold initialBits bitLength
  simp only [show c.target≠0 by omega,show c.weights.length≠0 by omega,↓reduceIte]
  omega

end ConvexUnfolding.SectionC.BinarySourceFan
