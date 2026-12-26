module

public import ConvexUnfolding.Nets.Assembly.ReductionPrograms

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A registered normalizer from a registered exterior-acceptance decider

For a registered decider `D` (read on `pairWords x e`) and a fixed exterior
length `K`, `normalizerW D K x` is the binary count of the words `e` of length
`K` with `(D (pairWords x e)).headD false = true`:

* `normalizerW_value : value (normalizerW D K x) =
    countWords K (fun e => (D (pairWords x e)).headD false)`;
* `normalizerW_polyTime : PolyTime D → PolyTime (normalizerW D K)`.

The program is the complete binary enumeration of `CountingBridge.sumWords`
unrolled `K` times: `2^K` copies of `D` joined by registered additions. For the
construction `K = 2697` is a constant, so this is a polynomial-time program
with an astronomically large constant, like the prose factor program, which
loops over `2^2661` exterior states. The proofs are by induction on `K`; no
enumeration is executed, by the kernel or otherwise.
-/

@[expose] public section
namespace ConvexUnfolding.SectionH.Reduction.Normalizer

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.CountingBridge
open ConvexUnfolding.SectionH.Reduction.SourceShape

/-- Append one bit to the prefix half of `pairWords x prefix`. -/
def snocW (b : Bool) : W → W := pairWith firstWord (catW secondWord (constWord [b]))

theorem snocW_pair (b : Bool) (x p : W) : snocW b (pairWords x p)=pairWords x (p++[b]) := by
  simp [snocW,pairWith,catW_spec,constWord]

theorem snocW_polyTime (b : Bool) : PolyTime (snocW b) :=
  pairWith_polyTime _ _ firstWord_polyTime (catW_polyTime _ _ secondWord_polyTime (constWord_polyTime _))

/-- `cntW D n (pairWords x p)` counts the words `w` of length `n` with
`D (pairWords x (p ++ w))` accepting. -/
def cntW (D : W → W) : Nat → W → W
  | 0 => condWord D (constWord [true]) (constWord [])
  | n+1 => totalOf (fun w => cntW D n (snocW false w)) (fun w => cntW D n (snocW true w))

theorem cntW_polyTime (D : W → W) (hD : PolyTime D) : ∀n, PolyTime (cntW D n) := by
  intro n
  induction n with
  | zero => exact condWord_polyTime _ _ _ hD (constWord_polyTime _) (constWord_polyTime _)
  | succ n ih =>
    exact totalOf_polyTime _ _ (polyTime_comp (g:=cntW D n) ih (snocW_polyTime false))
      (polyTime_comp (g:=cntW D n) ih (snocW_polyTime true))

theorem cntW_value (D : W → W) : ∀(n : Nat) (x p : W),
    value (cntW D n (pairWords x p))=
      sumWords n (fun w => if (D (pairWords x (p++w))).headD false then 1 else 0) := by
  intro n
  induction n with
  | zero =>
    intro x p
    simp only [cntW,condWord_spec,constWord]
    rw [show sumWords 0 (fun w => if (D (pairWords x (p++w))).headD false then 1 else 0)=
      (if (D (pairWords x (p++[]))).headD false then 1 else 0) from rfl,List.append_nil]
    cases (D (pairWords x p)).headD false <;> rfl
  | succ n ih =>
    intro x p
    rw [cntW,totalOf_spec,total_value,snocW_pair,snocW_pair,ih,ih]
    rw [show sumWords (n+1) (fun w => if (D (pairWords x (p++w))).headD false then 1 else 0)=
      sumWords n (fun w => if (D (pairWords x (p++(false::w)))).headD false then 1 else 0)+
      sumWords n (fun w => if (D (pairWords x (p++(true::w)))).headD false then 1 else 0) from rfl]
    simp only [List.append_assoc,List.singleton_append]

/-- The registered normalizer: number of accepted exterior words of length `K`. -/
def normalizerW (D : W → W) (K : Nat) : W → W := fun x => cntW D K (pairWith (fun w => w) (constWord []) x)

theorem normalizerW_polyTime (D : W → W) (hD : PolyTime D) (K : Nat) : PolyTime (normalizerW D K) :=
  polyTime_comp (g:=cntW D K) (cntW_polyTime D hD K) (pairWith_polyTime _ _ polyTime_id (constWord_polyTime _))

theorem normalizerW_value (D : W → W) (K : Nat) (x : W) :
    value (normalizerW D K x)=countWords K (fun e => (D (pairWords x e)).headD false) := by
  simp only [normalizerW,pairWith,constWord]
  rw [cntW_value]
  simp only [List.nil_append]
  rfl

end ConvexUnfolding.SectionH.Reduction.Normalizer
