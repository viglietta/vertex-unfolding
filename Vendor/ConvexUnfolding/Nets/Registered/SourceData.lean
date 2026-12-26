module

public import ConvexUnfolding.Nets.Registered.CoreAssembly

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered source numbers `N` and the `ntW` piece

Module `ConvexUnfolding.Nets.Registered.SourceData`.

Proved:
* `srcNW`, binary `N = srcN x = 3·triples` from the registered unary `triplesW`:
  `srcNW_value` on valid words, `srcNW_polyTime` on all words;
* `ntWOf targetW := pairWith srcNW targetW` satisfies the `NTSpec` piece specification as soon
  as `targetW` computes `srcT x` in binary on valid words (`TargetSpec`).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection

/-- `3·triples` copies of `true`, then counted in binary. -/
def srcNW (x : W) : W :=
  lenW (appendWord (pairWith SectionH.Reduction.SourceShape.triplesW
    (fun x => appendWord (pairWith SectionH.Reduction.SourceShape.triplesW
      SectionH.Reduction.SourceShape.triplesW x)) x))

theorem srcNW_polyTime : PolyTime srcNW := by
  have t := SectionH.Reduction.SourceShape.triplesW_polyTime
  exact polyTime_comp (g:=lenW) lenW_polyTime
    (polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ t
      (polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ t t))))

theorem srcNW_value {x : W} {src : BinarySource.Source} (h : BinarySource.parse x=some src) :
    value (srcNW x)=srcN x := by
  have hl := SectionH.Reduction.SourceShape.triplesW_length x src h
  simp only [srcNW,pairWith,appendWord_pair,lenW_value,List.length_append,hl,srcN_of_parse h]
  omega

/-- The registered padded target, binary, on valid words. -/
def TargetSpec (targetW : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → value (targetW x)=srcT x

/-- The `ntW` piece from a registered target program. -/
def ntWOf (targetW : W → W) : W → W := pairWith srcNW targetW

theorem ntWOf_spec (targetW : W → W) (h : TargetSpec targetW) : NTSpec (ntWOf targetW) :=
  fun x src hx => ⟨srcNW x,targetW x,rfl,srcNW_value hx,h x src hx⟩

theorem ntWOf_polyTime (targetW : W → W) (h : PolyTime targetW) : PolyTime (ntWOf targetW) :=
  pairWith_polyTime _ _ srcNW_polyTime h

end ConvexUnfolding.SectionI.Reg
