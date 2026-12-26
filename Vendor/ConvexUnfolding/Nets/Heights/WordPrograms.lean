module

public import ConvexUnfolding.Nets.Heights.BaselineProgram
public import ConvexUnfolding.Nets.Heights.Frozen
public import ConvexUnfolding.Nets.Assembly.SourceShape

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The selection and schedule programs on the source word

`nW = 3 * |triplesW x|` is the registered `N = srcN x`
(`nW_value`). Every other input is a registered program supplied by its owning component: the padded
target `targetW` (REG), `H` (EXT, in unary for `xi`, in binary for `k`), and `A`, `A0`, `Cv`, `Cp`
(CON/REG). Each program below is `PolyTime` whenever the supplied programs are. On valid words its
meaning is the Lean selection (`Con.boxPoint`, `ReliefSelection.upperRelief`, ...), or the schedule's
`k`, as soon as the supplied programs have the stated values.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.ReliefSelection.Programs
open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents)
open ConvexUnfolding.SectionB.FiniteSchedule (squeezePower withDefaults)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-- The registered `N = 3r`. -/
def nW : Word → Word := threeTimesLen SectionH.Reduction.SourceShape.triplesW
theorem nW_polyTime : PolyTime nW :=
  threeTimesLen_polyTime _ SectionH.Reduction.SourceShape.triplesW_polyTime
theorem nW_value {x : W} {src : BinarySource.Source} (hx : BinarySource.parse x=some src) :
    value (nW x)=srcN x := by
  rw [nW, threeTimesLen_value, SectionH.Reduction.SourceShape.triplesW_length x src hx,
    Interface.srcN_of_parse hx]

theorem srcT_pos {x : W} {src : BinarySource.Source} (hx : BinarySource.parse x=some src) :
    1≤srcT x := by
  rw [Interface.srcT_of_parse hx]; exact sourceT_pos src hx

/-- `t_i` of `Con.boxPoint` needs `2^350 * relief_i`; the programs give the reliefs themselves. -/
def baselineOfW (i : Nat) (targetW : Word → Word) : Word → Word := baselineW i ∘ targetW
def upperOfW (targetW : Word → Word) : Word → Word := upperW ∘ targetW
def lowerOfW (targetW : Word → Word) : Word → Word := lowerW ∘ targetW
def epsOfW (targetW : Word → Word) : Word → Word := epsW ∘ pairWith nW targetW
def xiOfW (unaryH : Word → Word) : Word → Word := xiW ∘ unaryH

theorem baselineOfW_polyTime (i : Nat) (targetW : Word → Word) (h : PolyTime targetW) :
    PolyTime (baselineOfW i targetW) := PolyTime.comp (baselineW_polyTime i) h
theorem upperOfW_polyTime (targetW : Word → Word) (h : PolyTime targetW) :
    PolyTime (upperOfW targetW) := PolyTime.comp upperW_polyTime h
theorem lowerOfW_polyTime (targetW : Word → Word) (h : PolyTime targetW) :
    PolyTime (lowerOfW targetW) := PolyTime.comp lowerW_polyTime h
theorem epsOfW_polyTime (targetW : Word → Word) (h : PolyTime targetW) : PolyTime (epsOfW targetW) :=
  PolyTime.comp epsW_polyTime (pairWith_polyTime _ _ nW_polyTime h)
theorem xiOfW_polyTime (unaryH : Word → Word) (h : PolyTime unaryH) : PolyTime (xiOfW unaryH) :=
  PolyTime.comp xiW_polyTime h

/-- Meaning on valid words: the four box coordinates' ingredients and `rho`, `rl`, `xi`. -/
theorem selection_programs_meaning (targetW unaryH : Word → Word) {x : W} {src : BinarySource.Source}
    (hx : BinarySource.parse x=some src) (hT : value (targetW x)=srcT x) :
    (∀ i, Represents (baselineOfW i targetW x) (baselineRelief i (srcT x))) ∧
    Represents (upperOfW targetW x) (upperRelief (srcT x)) ∧
    Represents (lowerOfW targetW x) (lowerRelief (srcT x)) ∧
    Represents (epsOfW targetW x) (Con.boxPoint (srcN x) (srcT x)).2.2.2 ∧
    Represents (xiOfW unaryH x) (reliefParameter (unaryH x).length) := by
  have h1 : 1≤value (targetW x) := by rw [hT]; exact srcT_pos hx
  refine ⟨fun i => ?_, ?_, ?_, ?_, xiW_represents _⟩
  · have := baselineW_represents i (targetW x) h1; rw [hT] at this; exact this
  · have := upperW_represents (targetW x) h1; rw [hT] at this; exact this
  · have := lowerW_represents (targetW x) h1; rw [hT] at this; exact this
  · have := epsW_represents (nW x) (targetW x) h1
    rw [hT, nW_value hx] at this
    exact this

/-- The registered schedule exponent `k` from the word. -/
def scheduleOfW (targetW HW AW A0W CvW CpW : Word → Word) : Word → Word :=
  scheduleW ∘ pairWith nW (pairWith targetW (pairWith HW (pairWith AW (pairWith A0W
    (pairWith CvW CpW)))))

theorem scheduleOfW_polyTime (targetW HW AW A0W CvW CpW : Word → Word) (hT : PolyTime targetW)
    (hH : PolyTime HW) (hA : PolyTime AW) (hA0 : PolyTime A0W) (hCv : PolyTime CvW)
    (hCp : PolyTime CpW) : PolyTime (scheduleOfW targetW HW AW A0W CvW CpW) :=
  PolyTime.comp scheduleW_polyTime (pairWith_polyTime _ _ nW_polyTime (pairWith_polyTime _ _ hT
    (pairWith_polyTime _ _ hH (pairWith_polyTime _ _ hA (pairWith_polyTime _ _ hA0
      (pairWith_polyTime _ _ hCv hCp))))))

/-- Meaning: `k = squeezePower (Interface.scheduleInputs x s)`, i.e. `s.k` under `ScheduleRule`. -/
theorem scheduleOfW_value (targetW HW AW A0W CvW CpW : Word → Word) {x : W}
    {src : BinarySource.Source} (hx : BinarySource.parse x=some src) (s : Interface.Schedule)
    (hT : value (targetW x)=srcT x) (hH : value (HW x)=s.H) (hA : value (AW x)=s.A)
    (hA0 : value (A0W x)=s.A0) (hCv : value (CvW x)=s.Cv) (hCp : value (CpW x)=s.Cp) :
    value (scheduleOfW targetW HW AW A0W CvW CpW x)=squeezePower (Interface.scheduleInputs x s) := by
  have h := scheduleW_value (nW x) (targetW x) (HW x) (AW x) (A0W x) (CvW x) (CpW x)
  rw [nW_value hx, hT, hH, hA, hA0, hCv, hCp] at h
  have e1 : pairWith nW (pairWith targetW (pairWith HW (pairWith AW (pairWith A0W
      (pairWith CvW CpW))))) x=tuple7 (nW x) (targetW x) (HW x) (AW x) (A0W x) (CvW x) (CpW x) := by
    simp only [pairWith, tuple7]
  have e2 : Interface.scheduleInputs x s=withDefaults (srcN x) (srcT x) s.H s.A s.A0 s.Cv (some s.Cp) := by
    unfold Interface.scheduleInputs; rfl
  rw [scheduleOfW, Function.comp_apply, e1, e2]
  exact h

theorem scheduleOfW_rule (targetW HW AW A0W CvW CpW : Word → Word) {x : W}
    {src : BinarySource.Source} (hx : BinarySource.parse x=some src) (s : Interface.Schedule)
    (cert : SectionC.LiteralBodyCertificate.Certificate) (hs : Interface.ScheduleRule x cert s)
    (hT : value (targetW x)=srcT x) (hH : value (HW x)=s.H) (hA : value (AW x)=s.A)
    (hA0 : value (A0W x)=s.A0) (hCv : value (CvW x)=s.Cv) (hCp : value (CpW x)=s.Cp) :
    value (scheduleOfW targetW HW AW A0W CvW CpW x)=s.k := by
  rw [scheduleOfW_value targetW HW AW A0W CvW CpW hx s hT hH hA hA0 hCv hCp]
  exact hs.2.2.2.2.2.2.symm

/-- `squeeze = 2^-k` from a word of length `k` (unary `k`; `2^-k` has `k+1` bits). -/
def squeezeW : Word → Word := encW (cst 1) (pow2P (fun w => w))
/-- The height `u = squeeze^2 = 2^-2k` from a word of length `k`. -/
def heightW : Word → Word := encW (cst 1) (pow2P (rep2 (fun w => w)))

theorem squeezeW_polyTime : PolyTime squeezeW :=
  encW_polyTime _ _ (cst_polyTime _) (pow2P_polyTime _ polyTime_id)
theorem heightW_polyTime : PolyTime heightW :=
  encW_polyTime _ _ (cst_polyTime _) (pow2P_polyTime _ (rep2_polyTime _ polyTime_id))

theorem squeezeW_represents (w : Word) : Represents (squeezeW w) (squeeze w.length) := by
  apply encW_represents
  · rw [pow2P_value]; exact Nat.two_pow_pos _
  · rw [pow2P_value, cst_value, natPow_cast]; unfold squeeze SectionC.DyadicBounds.power; rfl

theorem heightW_represents (w : Word) : Represents (heightW w) (height w.length) := by
  apply encW_represents
  · rw [pow2P_value]; exact Nat.two_pow_pos _
  · rw [pow2P_value, cst_value, rep2_length, natPow_cast, height_eq]
    unfold SectionC.DyadicBounds.power; rfl

end ConvexUnfolding.SectionI.ReliefSelection.Programs
