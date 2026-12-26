module

public import ConvexUnfolding.Machines.Verifier.RegisteredVerifier
public import ConvexUnfolding.Machines.Verifier.BodySemantics
public import ConvexUnfolding.Machines.Verifier.CountingWitness
public import ConvexUnfolding.Formula.CNSCookLevin

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The literal CNS counting function is in the actual registered machine #P
class. The concrete total polynomial-time machine accepts exactly paired
source words and assignments of the declared length. Its count is combined
with the separately proved parsimonious Cook–Levin reduction.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity Complexity.StackPair
open Complexity.StackMachine (set)
open ConvexUnfolding.MachineCounting

theorem verifyExpected_accept_iff (B : Nat) (r : Store)
    (hsource : (r source).length≤B) (hcertificate : (r certificate).length≤B) :
    (∃ out, verifyExpected B r=some out) ↔ check (r source) (r certificate)=true := by
  constructor
  · rintro ⟨out,hout⟩
    unfold verifyExpected at hout
    obtain ⟨tail,hh,hbody⟩ := Option.bind_eq_some_iff.mp hout
    have hheader := (headerExpected_correct r tail).mp hh
    have hlen := congrArg List.length hheader
    simp only [List.length_append,List.length_cons,List.length_replicate] at hlen
    have htail : tail.length≤B := by omega
    obtain ⟨f,hparse,hsat⟩ := (bodyStep_accept_iff B _).mp ⟨out,hbody⟩
    have hp : parseCNFBounded B (r certificate).length tail=some (f,[]) := by
      simpa using hparse
    have hs : satWordCheck f (r certificate)=true := by simpa using hsat
    obtain ⟨s2,hcount,hclauses⟩ :=
      (parseCNFBounded_iff_syntax B (r certificate).length tail htail hcertificate f []).mp hp
    have hsyntax : BinarySource.CNSSyntax ⟨(r certificate).length,f⟩ (r source) := by
      refine ⟨List.replicate (r certificate).length true++false::tail,tail,s2,?_,rfl,hcount,hclauses⟩
      simpa only [List.append_assoc] using hheader
    apply (check_iff (r source) (r certificate)).mpr
    exact ⟨⟨(r certificate).length,f⟩,
      (BinarySource.parse_iff_syntax _ _).mpr hsyntax,rfl,hs⟩
  · intro hc
    obtain ⟨s,hparse,hw,hsat⟩ := (check_iff (r source) (r certificate)).mp hc
    obtain ⟨s0,tail,s2,hmagic,hunary,hcount,hclauses⟩ :=
      (BinarySource.parse_iff_syntax _ _).mp hparse
    have hheader : r source=BinarySource.magic++List.replicate (r certificate).length true++false::tail := by
      rw [hmagic,hunary,hw]
      simp only [List.append_assoc]
    have hh := (headerExpected_correct r tail).mpr hheader
    have hlen := congrArg List.length hheader
    simp only [List.length_append,List.length_cons,List.length_replicate] at hlen
    have htail : tail.length≤B := by omega
    have hp : parseCNFBounded B (r certificate).length tail=some (s.clauses,[]) := by
      apply (parseCNFBounded_iff_syntax B (r certificate).length tail htail hcertificate s.clauses []).mpr
      exact ⟨s2,hcount,by simpa only [hw] using hclauses⟩
    have hbody : ∃ out, bodyStep B (set (set r source tail) work [])=some out := by
      apply (bodyStep_accept_iff B _).mpr
      exact ⟨s.clauses,by simpa using hp,by simpa using hsat⟩
    obtain ⟨out,ho⟩ := hbody
    exact ⟨out,by simpa [verifyExpected,hh] using ho⟩

/-- Exact all-word verifier semantics. The declared number of variables fixes
the witness length; malformed source words and malformed formula bodies reject. -/
theorem machine_accepts_check (bits witness : Word) :
    Accepts machine (pairWords bits witness) ↔ check bits witness=true := by
  rw [machine_accepts_expected]
  have hb : bits.length≤(pairWords bits witness).length := by simp [pairWords]
  have hw : witness.length≤(pairWords bits witness).length := by simp [pairWords]; omega
  have h := verifyExpected_accept_iff (pairWords bits witness).length
    (unpackedRegisters (pairWords bits witness).length bits witness)
    (by change bits.length≤_; exact hb) (by change witness.length≤_; exact hw)
  simpa [expected,unpackedRegisters] using h

/-- Literal CNS-v1 counting is computed by the actual polynomially clocked
nondeterministic machine model, through the proved verifier/path equivalence. -/
theorem cns_inSharpP : InSharpP BinarySource.count := by
  apply inSharpP_of_inVerifierSharpP
  refine ⟨machine,1,1,check,machine_polynomialTime,machine_accepts_check,?_⟩
  intro bits
  exact (bounded_check_count bits).symm

/-- Parsimonious #P completeness for the literal binary CNS-v1 source language.
Both the hardness reduction and the accepting-path membership are registered
polynomial-time machine constructions. -/
theorem cns_sharpPComplete : SharpPComplete BinarySource.count :=
  ⟨cns_inSharpP,BinarySource.CookLevin.cns_sharpPHard⟩

/-- The unchanged indexed-subset compiler has the same count on every CNS
word, including malformed words, so the proved counting machine also computes
its output-fiber count. This is an extensional counting theorem. -/
theorem compiled_source_inSharpP : InSharpP BinarySource.compiledCount := by
  have he : BinarySource.compiledCount=BinarySource.count :=
    funext (fun bits=>(BinarySource.count_eq_compiledCount bits).symm)
  rw [he]
  exact cns_inSharpP

theorem compiled_source_sharpPComplete : SharpPComplete BinarySource.compiledCount :=
  ⟨compiled_source_inSharpP,BinarySource.CookLevin.compiled_source_sharpPHard⟩

end ConvexUnfolding.CNSVerifier.Full
