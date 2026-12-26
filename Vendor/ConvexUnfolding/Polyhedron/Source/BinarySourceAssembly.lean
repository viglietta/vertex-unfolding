module

public import ConvexUnfolding.Polyhedron.Source.SourceAggregateCertificate
public import ConvexUnfolding.Polyhedron.BinarySourceFan

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Data-only actual CNS-to-full-source/fixed expression-body composition. The
compression and fixed relief schedule remain explicit inputs. This is not the
registered binary CUN constructor or a global convexity theorem. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.BinarySourceAssembly
open ConvexUnfolding.SectionC
open Complexity.SAT
open CircuitProgram LiteralStellarBirth LiteralBodyCertificate KeyedInterpreter
  FixedAssociation SourceConstructor SourceFinitePrecision SourceOverlay SourceReferenceSplice
  SourceAggregateCertificate AnalyticCircuit PointwiseSpatialArea PointwiseEvaluation

structure Output where
  compiled : BinarySource.Compiled
  environment : List Node
  fixedState : State
  facets : List EFacet
  certificate : Certificate

/-- Every field is computed data. No correctness or cost field is carried
by this executable output record. Malformed CNS exits before macro execution. -/
def construct (bits : Word) (compression : Nat) (relief : Nat → Rat) : Option Output := do
  let c ← BinarySource.compile bits
  let env ← run [] MacroCircuitData.program
  let last ← KeyedInterpreter.history (MacroStores.initial env c.weights.length)
    (fixedOperations c.weights.length relief)
  let out ← readFaces
    (macroOverlay last c.target compression c.weights (initialBits c.target c.weights.length compression))
    (fullLabels c.weights.length)
  let cert ← checkBody out
  return ⟨c,env,last,out,cert⟩

theorem malformed_rejected (bits : Word) (compression : Nat) (relief : Nat → Rat)
    (h : BinarySource.parse bits=none) : construct bits compression relief=none := by
  simp [construct,BinarySource.compile,h]

/-- Actual successful CNS compilation supplies all source validity and
arithmetic hypotheses for the complete interleaved expression body. -/
theorem compiled_assembly_spatial (bits : Word) (compression : Nat) (relief : Nat → Rat)
    (c : BinarySource.Compiled) (hc : BinarySource.compile bits=some c) :
    ∃o : Output, construct bits compression relief=some o ∧ o.compiled=c ∧
      run [] MacroCircuitData.program=some o.environment ∧
      KeyedInterpreter.history (MacroStores.initial o.environment c.weights.length)
        (fixedOperations c.weights.length relief)=some o.fixedState ∧
      readFaces
        (macroOverlay o.fixedState c.target compression c.weights
          (initialBits c.target c.weights.length compression))
        (fullLabels c.weights.length)=some o.facets ∧
      o.facets.length=1798+2*c.weights.length ∧
      o.facets.length≤1798+24*bits.length ∧
      checkBody o.facets=some o.certificate ∧ SemanticBounds o.facets o.certificate ∧
      (∀v, (macroOverlay o.fixedState c.target compression c.weights
          (initialBits c.target c.weights.length compression)).points v=none ↔ ¬v<901+c.weights.length) ∧
      ∀s, InDomain o.certificate.domain (s*s) → ∀f, f∈o.facets →
        PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
        (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
        0<value (s*s) (physicalArea f) ∧ IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
        ∀A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  obtain ⟨hr,hlen,hw,hs,hT,_⟩ := BinarySource.compiled_contract bits c hc
  obtain ⟨env,last,out,cert,henv,hkey,hread,hcount,hcert,hsem,hd,harea⟩ :=
    actual_source_fixed_spatial_body c.target compression c.weights relief (by omega) hT hw hs
  have hbound := (BinarySource.compiled_triple_bound bits c hc).2
  refine ⟨⟨c,env,last,out,cert⟩,?_,rfl,henv,hkey,hread,hcount,(show out.length≤1798+24*bits.length by omega),hcert,hsem,hd,harea⟩
  simp [construct,hc,henv,hkey,hread,hcert]

/-- All words are covered: actual full assembly succeeds precisely when the
unchanged source compiler succeeds. This is a semantic theorem, not a
registered all-input running-time bound. -/
theorem construct_isSome_iff (bits : Word) (compression : Nat) (relief : Nat → Rat) :
    (construct bits compression relief).isSome=(BinarySource.compile bits).isSome := by
  cases hc : BinarySource.compile bits with
  | none => simp [construct,hc]
  | some c =>
    obtain ⟨o,ho,_⟩ := compiled_assembly_spatial bits compression relief c hc
    simp [ho]

theorem actual_face_bound (bits : Word) (compression : Nat) (relief : Nat → Rat) (o : Output)
    (ho : construct bits compression relief=some o) : o.facets.length≤1798+24*bits.length := by
  cases hc : BinarySource.compile bits with
  | none => simp [construct,hc] at ho
  | some c =>
    obtain ⟨p,hp,_,_,_,_,_,hbound,_⟩ := compiled_assembly_spatial bits compression relief c hc
    have he : p=o := Option.some.inj (hp.symm.trans ho)
    simpa only [he] using hbound

end ConvexUnfolding.SectionD.BinarySourceAssembly
