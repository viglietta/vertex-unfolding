module

public import ConvexUnfolding.Nets.Heights.ReliefSelection
public import ConvexUnfolding.Nets.Body.Interface

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The relief rule and the schedule rule under the names of the design notes §3

They live in namespace
`ConvexUnfolding.SectionI.Con`, module `ConvexUnfolding.Nets.Heights.Frozen`.

* `Con.boxPoint N T = (t0, t1, t2, ε)` with `t_i = floor_sqrt(...) * 2^350` (`ReliefSelection.boxCoord`)
  and `ε = 1/(2^100000 (N+1)^4 T^4)` (`ReliefSelection.reliefEpsilon`).
* `Con.relief N T ξ` = the inherited birth schedule `literalReliefs` at `ρ_U = 1/(2^768 T)`,
  `ρ_L = ρ_U/2^32`, `ε`, `ξ`, and the three `floor_sqrt` baseline reliefs (literal port of
  `construct` + `perturb_active_guards`, see `ConvexUnfolding.Nets.Heights.ReliefSelection`).
* `Con.relief_box : Interface.BoxRule relief boxPoint` (every `N`, `T`, `ξ`, including `T = 0`).
* `Con.relief_spec : Interface.ReliefSpec relief` (every valid word, every `0 ≤ ξ ≤ 1`).
* `Con.scheduleWith CpOf CvOf H x : Interface.Schedule`: the Python schedule of `reduce_word`, read
  off the reference `Interface.referenceOf relief x L ξ` (`L = compressionBits (H x)`,
  `ξ = 2^-(2 H x + 12)`, i.e. CON's `reference H x` verbatim): `A = certificate.error`,
  `A0 = certificate.domain`, `Cp = CpOf o`, `Cv = CvOf o`, `k = squeezePower (scheduleInputs x s)`.
  The coordinate-bit functions `Cp`, `Cv` of the design notes are CON's; `Con.schedule H` is
  `scheduleWith Con.Cp Con.Cv H` (one line, added once CON's `Cp`/`Cv` exist).
* `Con.schedule_rule_with`: `Interface.ScheduleRule` and the three field equations of
  the design notes's `schedule_rule`, for any `CpOf ≤ CvOf`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con
open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength reliefExponent compressionBits squeezePower
  withDefaults)
open ConvexUnfolding.SectionC.FixedGuardConstruction (literalReliefs)
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-- `(t0, t1, t2, ε)` of the Theorem A box for `N` padded weights and target `T`. -/
def boxPoint (N T : Nat) : Rat × Rat × Rat × Rat :=
  (boxCoord 0 T, boxCoord 1 T, boxCoord 2 T, reliefEpsilon N T)

/-- The 887 fixed birth reliefs of `perturb_active_guards(construct(weights, T, L), ξ)`. -/
def relief (N T : Nat) (xi : Rat) : Nat → Rat :=
  literalReliefs (upperRelief T) (lowerRelief T) (reliefEpsilon N T) xi
    (baselineRelief 0 T) (baselineRelief 1 T) (baselineRelief 2 T)

theorem relief_parameter (N T H : Nat) : relief N T (reliefParameter H)=selectedRelief N T H := rfl

theorem relief_box : Interface.BoxRule relief boxPoint := by
  intro N T xi
  have e1 : upperRelief T=1/(T:Rat)/power 768 := by
    unfold upperRelief; simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]
  have e2 : lowerRelief T=1/(T:Rat)/power 800 := by
    unfold lowerRelief
    rw [e1, show (800:Nat)=768+32 from rfl, power_add]
    simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]
    grind
  have e3 : ∀ i, baselineRelief i T=boxCoord i T/power 350 := by
    intro i; unfold boxCoord
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (power_ne_zero 350), Rat.mul_one]
  unfold relief boxPoint boxRelief
  dsimp only
  rw [e1, e2, e3 0, e3 1, e3 2]

theorem srcN_eq {x : W} {src : BinarySource.Source} (hx : BinarySource.parse x=some src) :
    srcN x=sourceN src := by
  rw [Interface.srcN_of_parse hx]
  exact ((sourceN_eq_aux src hx)).symm
where
  sourceN_eq_aux (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
      sourceN src=3*(BinarySource.compileSource src).triples := by
    have hc : BinarySource.compile x=some (BinarySource.compileSource src) := by
      simp [BinarySource.compile, hx]
    exact (BinarySource.compiled_contract x _ hc).2.1

theorem relief_spec : Interface.ReliefSpec relief := by
  intro x src hx xi hxi0 hxi1
  have hN := srcN_eq hx
  have hTe : srcT x=sourceT src := Interface.srcT_of_parse hx
  rw [hN, hTe]
  have hT := sourceT_pos src hx
  have hT1 : 1≤sourceT src := hT
  obtain ⟨g0,g1,g2⟩ := glob_f_eq
  obtain ⟨b0l,b0h⟩ := baseline_box 0 (sourceT src) hT1
  obtain ⟨b1l,b1h⟩ := baseline_box 1 (sourceT src) hT1
  obtain ⟨b2l,b2h⟩ := baseline_box 2 (sourceT src) hT1
  obtain ⟨e0,e1⟩ := reliefEpsilon_bounds (sourceN src) (sourceT src) hT
  unfold baselineK at b0l b1l b2l
  refine ⟨boxCoord 0 (sourceT src), boxCoord 1 (sourceT src), boxCoord 2 (sourceT src),
    reliefEpsilon (sourceN src) (sourceT src),
    by exact_mod_cast hT1, ?_, b0h, ?_, b1h, ?_, b2h, e0, e1, hxi0, hxi1, ?_⟩
  · rw [g0]; exact b0l
  · rw [g1]; exact b1l
  · rw [g2]; exact b2l
  · exact relief_box _ _ xi

/-- The schedule of `reduce_word`, read off the reference at `(L, ξ)` determined by `H x`
(CON's `reference H x` verbatim), for coordinate-bit functions `CpOf`, `CvOf`. On a word whose
reference is `none` (malformed source, or a failed construction) the analytic fields are `0`. -/
def scheduleWith (CpOf CvOf : SectionD.BinarySourceAssembly.Output → Nat) (H : W → Nat) (x : W) :
    Interface.Schedule :=
  let L := compressionBits (H x)
  let xi : Rat := 1/power (reliefExponent (H x))
  match Interface.referenceOf relief x L xi with
  | some o =>
    { H := H x, L := L, xi := xi, A := o.certificate.error, A0 := o.certificate.domain,
      Cp := CpOf o, Cv := CvOf o,
      k := squeezePower (withDefaults (srcN x) (srcT x) (H x) o.certificate.error
        o.certificate.domain (CvOf o) (some (CpOf o))) }
  | none =>
    { H := H x, L := L, xi := xi, A := 0, A0 := 0, Cp := 0, Cv := 0,
      k := squeezePower (withDefaults (srcN x) (srcT x) (H x) 0 0 0 (some 0)) }

/-- The design notes `schedule_rule`, for any coordinate-bit functions with `CpOf ≤ CvOf`. -/
theorem schedule_rule_with (CpOf CvOf : SectionD.BinarySourceAssembly.Output → Nat)
    (hCpv : ∀ o, CpOf o≤CvOf o) (H : W → Nat) (hH : ∀ x, 1≤H x) :
    ∀ x src o, BinarySource.parse x=some src →
      Interface.referenceOf relief x (compressionBits (H x)) (1/power (reliefExponent (H x)))=some o →
      Interface.ScheduleRule x o.certificate (scheduleWith CpOf CvOf H x) ∧
      (scheduleWith CpOf CvOf H x).H=H x ∧ (scheduleWith CpOf CvOf H x).Cp=CpOf o ∧
      (scheduleWith CpOf CvOf H x).Cv=CvOf o := by
  intro x src o _ hr
  unfold scheduleWith
  dsimp only
  rw [hr]
  exact ⟨⟨hH x, rfl, rfl, rfl, rfl, hCpv o, rfl⟩, rfl, rfl, rfl⟩

end ConvexUnfolding.SectionI.Con
