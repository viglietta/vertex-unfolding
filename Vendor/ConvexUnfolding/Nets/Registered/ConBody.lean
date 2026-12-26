module

public import ConvexUnfolding.Nets.Registered.ExprEval
public import ConvexUnfolding.Nets.Registered.MapWith
public import ConvexUnfolding.Nets.Body.SizeBounds

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# REG composition on the frozen CON definitions

Module `ConvexUnfolding.Nets.Registered.ConBody`.

Instantiates the generic constructor of `ConvexUnfolding.Nets.Registered.Composition` at CON's frozen
`Con.physicalBody` / `Con.bodyData`, and gives
the registered pieces of `Con.physicalPoint` and `Con.facetRecord` for a fixed circuit.

Proved:
* `squeezeW`, `paramW`: from a unary word of length `k`, words representing `Con.squeezeOf k`
  and `squeezeOf k * squeezeOf k` (all-input `PolyTime`);
* `pointW e`: for a fixed `E3` circuit triple, a registered program with
  `RepresentsPoint (pointW e sw) ⟨value (s*s) e.x, value (s*s) e.y, s * value (s*s) e.z⟩`
  whenever `sw` represents `s`; hence `pointW (vertexE3 o v)` represents `Con.physicalPoint o s v`
  (`pointW_physicalPoint`);
* `areaW f`: represents the area field `2 * value (s*s) (physicalArea f)` of `Con.facetRecord`;
* `CoreSpec coreW H`: the remaining obligation, stated on the frozen `Con.physicalBody`;
* `bodyW_meaning_con`: `CoreSpec` + `heightW` value/bound ⇒
  `Interface.BodyMeaning (bodyWOf c d heightW coreW) encodeData (Con.bodyData H)`;
* `bodyW_polyTime_con`: `PolyTime heightW`, and `PolyTime coreW` under `Con.SizeBoundsStatement`,
  give `PolyTime (bodyWOf c d heightW coreW)` under `Con.SizeBoundsStatement`
;
* `reg_contract_con`: the three REG obligations of `Interface.reduction_from_contract` at
  `bodyData = Con.bodyData H`, from the above hypotheses.

The fixed-circuit programs here do not cover the input-dependent source circuits.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField (ratMul ratMul_polyTime)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents RepresentsPoint)
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.ExprSafety (E3)

/-! ## The squeeze parameter -/

/-- `squeezeW w` represents `Con.squeezeOf |w|`. -/
def squeezeW : W → W := halfPowW

theorem squeezeW_represents (w : W) : Represents (squeezeW w) (Con.squeezeOf w.length) :=
  halfPowW_represents w

theorem squeezeW_polyTime : PolyTime squeezeW := halfPowW_polyTime

/-- From a word representing `s`, a word representing `s*s`. -/
def squareW (w : W) : W := ratMul (pairWith (fun w => w) (fun w => w) w)

theorem squareW_represents {w : W} {s : Rat} (h : Represents w s) : Represents (squareW w) (s*s) :=
  Represents.mul h h

theorem squareW_polyTime : PolyTime squareW :=
  polyTime_comp (g:=ratMul) ratMul_polyTime (pairWith_polyTime _ _ polyTime_id polyTime_id)

/-- `paramW w` represents `u = s*s` with `s = Con.squeezeOf |w|`. -/
def paramW (w : W) : W := squareW (squeezeW w)

theorem paramW_represents (w : W) :
    Represents (paramW w) (Con.squeezeOf w.length*Con.squeezeOf w.length) :=
  squareW_represents (squeezeW_represents w)

theorem paramW_polyTime : PolyTime paramW :=
  polyTime_comp (g:=squareW) squareW_polyTime squeezeW_polyTime

/-! ## Fixed-circuit physical points and areas -/

/-- Registered physical point of a fixed circuit triple, from a word representing `s`. -/
def pointW (e : E3) (sw : W) : W :=
  pairWords (evalW e.x (squareW sw))
    (pairWords (evalW e.y (squareW sw)) (ratMul (pairWords sw (evalW e.z (squareW sw)))))

theorem pointW_polyTime (e : E3) : PolyTime (pointW e) := by
  have hx := polyTime_comp (g:=evalW e.x) (evalW_polyTime _) squareW_polyTime
  have hy := polyTime_comp (g:=evalW e.y) (evalW_polyTime _) squareW_polyTime
  have hz := polyTime_comp (g:=evalW e.z) (evalW_polyTime _) squareW_polyTime
  exact pairWith_polyTime _ _ hx (pairWith_polyTime _ _ hy
    (polyTime_comp (g:=ratMul) ratMul_polyTime (pairWith_polyTime _ _ polyTime_id hz)))

theorem pointW_represents (e : E3) {sw : W} {s : Rat} (h : Represents sw s) :
    RepresentsPoint (pointW e sw)
      ⟨SectionC.PointwiseEvaluation.value (s*s) e.x,SectionC.PointwiseEvaluation.value (s*s) e.y,
        s*SectionC.PointwiseEvaluation.value (s*s) e.z⟩ := by
  have hu := squareW_represents h
  refine ⟨?_,?_,?_⟩
  · simpa [pointW] using evalW_represents e.x hu
  · simpa [pointW] using evalW_represents e.y hu
  · simpa [pointW] using Represents.mul h (evalW_represents e.z hu)

/-- The fixed-circuit program of vertex `v` represents CON's physical point. -/
theorem pointW_physicalPoint (o : SectionD.BinarySourceAssembly.Output) (v : Nat) {sw : W} {s : Rat}
    (h : Represents sw s) : RepresentsPoint (pointW (Con.vertexE3 o v) sw) (Con.physicalPoint o s v) :=
  pointW_represents _ h

/-- Registered doubled physical area of a fixed facet circuit, from a word representing `s`. -/
def areaW (f : SectionC.LiteralStellarBirth.EFacet) (sw : W) : W :=
  evalW (Expr.mul (Expr.const 2) (SectionC.LiteralBodyCertificate.physicalArea f)) (squareW sw)

theorem areaW_polyTime (f : SectionC.LiteralStellarBirth.EFacet) : PolyTime (areaW f) :=
  polyTime_comp (g:=evalW _) (evalW_polyTime _) squareW_polyTime

theorem areaW_facetRecord (q : SectionC.HistoryPlan.Labels) (f : SectionC.LiteralStellarBirth.EFacet)
    {sw : W} {s : Rat} (h : Represents sw s) : Represents (areaW f sw) (Con.facetRecord s (q,f)).2 :=
  evalW_represents _ (squareW_represents h)

/-! ## Composition on the frozen CON body -/

/-- **The remaining core obligation**, on CON's frozen `physicalBody`: on every valid word, the
core program fed with the word and the coefficient height in unary represents the physical body. -/
def CoreSpec (coreW : W → W) (H : W → Nat) : Prop :=
  ∀x src, BinarySource.parse x=some src →
    RepresentsBody (coreW (pairWords x (List.replicate (H x) true))) (Con.physicalBody H x)

theorem bodyW_meaning_con (c d : Nat) (heightW coreW : W → W) (H : W → Nat)
    (hv : ∀x src, BinarySource.parse x=some src → value (heightW x)=H x)
    (hb : ∀x src, BinarySource.parse x=some src → H x≤c*x.length+d)
    (hcore : CoreSpec coreW H) :
    BodyMeaning (bodyWOf c d heightW coreW) encodeData (Con.bodyData H) :=
  bodyWOf_meaning c d heightW coreW H Con.physicalBody hv hb hcore

theorem bodyW_polyTime_con (c d : Nat) (heightW coreW : W → W) (hh : PolyTime heightW)
    (hc : Con.SizeBoundsStatement → PolyTime coreW) (hs : Con.SizeBoundsStatement) :
    PolyTime (bodyWOf c d heightW coreW) :=
  bodyWOf_polyTime c d heightW coreW hh (hc hs)

/-- **REG's three obligations of `Interface.reduction_from_contract`** at `bodyData = Con.bodyData H`,
for the constructor `bodyWOf c d heightW coreW`. -/
theorem reg_contract_con (c d : Nat) (heightW coreW : W → W) (H : W → Nat)
    (hs : Con.SizeBoundsStatement) (hh : PolyTime heightW)
    (hc : Con.SizeBoundsStatement → PolyTime coreW)
    (hv : ∀x src, BinarySource.parse x=some src → value (heightW x)=H x)
    (hb : ∀x, H x≤c*x.length+d) (hcore : CoreSpec coreW H) :
    PolyTime (bodyWOf c d heightW coreW) ∧ EncodeSpec encodeData ∧
      BodyMeaning (bodyWOf c d heightW coreW) encodeData (Con.bodyData H) :=
  ⟨bodyW_polyTime_con c d heightW coreW hh hc hs,encodeData_spec,
    bodyW_meaning_con c d heightW coreW H hv (fun x _ _ => hb x) hcore⟩

end ConvexUnfolding.SectionI.Reg
