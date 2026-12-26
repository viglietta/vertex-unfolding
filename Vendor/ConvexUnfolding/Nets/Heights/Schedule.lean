module

public import ConvexUnfolding.Nets.Heights.ReliefSelection

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The height schedule of `reduce_word` as a function of the parsed source

`reduction_pipeline.reduce_word` calls

    schedule = build_schedule(n, target, H, A, A0, cv, margin_loss_bits=2, Cp=Cp)
    squeeze  = Q(1, 1<<schedule['final_squeeze_power'])
    family   = build_family(squeeze*squeeze, reference)

with `n = len(weights)`, `target = T`, `H` the coefficient height of the exterior-row pass,
`A = coordinate_error_power`, `A0 = u_domain_power` (analytic certificate), `cv = max(Cp, height bits)`
and `Cp = projected_coordinate_bits` (reference constructor). The integer part of `build_schedule`
is the inherited literal port `SectionB.FiniteSchedule` (checked line by line against
the reference program by this component; `Bg` default `16Cv+16` = `withDefaults`).

Here: `scheduleOf src H A A0 Cv Cp` (the exact `Inputs` record of that call, `N`, `T` from
`compileSource`), `squeezeExp` (`k`), `squeeze = 2^-k`, `height = squeeze*squeeze = 2^-2k` (the `u`
of the physical body), `compression = L = 545H+3329`, and the relief parameter `xi`.

Proved, for every valid source word:
* `schedule_validation`: the Python input checks of `build_schedule` (`N, T ≥ 1`) hold, given
  `H, Cv, Cp ≥ 1`; all Python `assert`s of `build_schedule` hold (`schedule_assertions`);
* `height_eq`: `u = 2^-(2k)`;
* `squeezeExp_le`, `squeezeExp_le_length`: `k ≤ A + A0 + 300 Cv + 30 Cp + 30 L + 20 LN + 20 LT +
  4 LF + 100000`, hence `k ≤ A + A0 + 300 Cv + 30 Cp + 16350 H + 1000 |x| + 300000`;
* bit sizes of every selected rational (`baselineRelief_dyadic`, `reliefEpsilon_size`,
  `upperRelief_size`, `precision_le_length`).

The bounds above are therefore polynomial in `|x|` exactly when those are.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionB.FiniteSchedule

/-- The exact arguments of `build_schedule` in `reduce_word`. -/
def scheduleOf (src : BinarySource.Source) (H A A0 Cv Cp : Nat) : Inputs :=
  withDefaults (sourceN src) (sourceT src) H A A0 Cv (some Cp)

/-- `final_squeeze_power`. -/
def squeezeExp (src : BinarySource.Source) (H A A0 Cv Cp : Nat) : Nat :=
  squeezePower (scheduleOf src H A A0 Cv Cp)

/-- `squeeze = Q(1, 1<<k)`. -/
def squeeze (k : Nat) : Rat := 1/power k

/-- The height `u = squeeze*squeeze` passed to `build_family`. -/
def height (k : Nat) : Rat := squeeze k*squeeze k

/-- `source_compression_bits = L`. -/
def compression (H : Nat) : Nat := compressionBits H

theorem height_eq (k : Nat) : height k=1/power (2*k) := by
  unfold height squeeze
  rw [show 2*k=k+k by omega, power_add]
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]

theorem compression_eq (H : Nat) : compression H=545*H+3329 := (source_parameters H).2.2.1

theorem sourceN_eq {x : _} (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    sourceN src=3*(BinarySource.compileSource src).triples ∧ 15≤sourceN src ∧
      sourceN src≤12*x.length ∧ sourceT src<4^(sourceN src) := by
  have hc : BinarySource.compile x=some (BinarySource.compileSource src) := by
    simp [BinarySource.compile, hx]
  have h := BinarySource.compiled_contract x _ hc
  have hb := BinarySource.compiled_triple_bound x _ hc
  unfold sourceN sourceT
  refine ⟨h.2.1, ?_, hb.2, h.2.2.2.2.2⟩
  have := h.1; have := h.2.1; omega

/-- The input validation of `build_schedule` passes on every valid source (given `H, Cv, Cp ≥ 1`). -/
theorem schedule_validation {x : _} (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (H A A0 Cv Cp : Nat) (hH : 1≤H) (hCv : 1≤Cv) (_hCp : 1≤Cp) :
    1≤(scheduleOf src H A A0 Cv Cp).N ∧ 1≤(scheduleOf src H A A0 Cv Cp).T ∧
    1≤(scheduleOf src H A A0 Cv Cp).H ∧ 1≤(scheduleOf src H A A0 Cv Cp).Cv ∧
    1≤(scheduleOf src H A A0 Cv Cp).Bg ∧ (scheduleOf src H A A0 Cv Cp).Cp=some Cp ∧
    (scheduleOf src H A A0 Cv Cp).marginLossBits=2 := by
  have h1 := (sourceN_eq src hx).2.1
  have h2 := sourceT_pos src hx
  refine ⟨?_, h2, hH, hCv, ?_, rfl, rfl⟩
  · change 1≤sourceN src; omega
  · change 1≤16*Cv+16; omega

/-- Every Python `assert` of `build_schedule` holds for the actual call (fields of `p`). -/
theorem schedule_assertions (src : BinarySource.Source) (H A A0 Cv Cp : Nat) :
    (rootRequirement (scheduleOf src H A A0 Cv Cp)≤referenceRequirement (scheduleOf src H A A0 Cv Cp) ∧
      virtualRequirement (scheduleOf src H A A0 Cv Cp)≤referenceRequirement (scheduleOf src H A A0 Cv Cp)) ∧
    (rowGapExponent (scheduleOf src H A A0 Cv Cp).H+2≤586+compressionBits (scheduleOf src H A A0 Cv Cp).H ∧
      rowGapExponent (scheduleOf src H A A0 Cv Cp).H+2≤gammaExponent (scheduleOf src H A A0 Cv Cp)+
        bitLength (scheduleOf src H A A0 Cv Cp).N+2*bitLength (scheduleOf src H A A0 Cv Cp).T) ∧
    ((scheduleOf src H A A0 Cv Cp).A0≤2*squeezeExp src H A A0 Cv Cp ∧
      (scheduleOf src H A A0 Cv Cp).A+24+4*denominatorBits (scheduleOf src H A A0 Cv Cp)≤
        4*squeezeExp src H A A0 Cv Cp ∧
      (scheduleOf src H A A0 Cv Cp).A+determinantBits (scheduleOf src H A A0 Cv Cp)+
        gammaExponent (scheduleOf src H A A0 Cv Cp)+1+bitLength (scheduleOf src H A A0 Cv Cp).N+
        2*bitLength (scheduleOf src H A A0 Cv Cp).T≤2*squeezeExp src H A A0 Cv Cp ∧
      (scheduleOf src H A A0 Cv Cp).A+12*(scheduleOf src H A A0 Cv Cp).Cv+21≤
        3*squeezeExp src H A A0 Cv Cp) :=
  ⟨reference_dominates_generic _, source_and_gamma_reserves _, squeeze_constraints _⟩

/-- Upper bound of `squeezePower` for any inputs with the wrapper defaults. -/
theorem squeezePower_le (p : Inputs) (Cp : Nat) (hBg : p.Bg=16*p.Cv+16) (hm : p.marginLossBits=2)
    (hCp : p.Cp=some Cp) :
    squeezePower p≤p.A+p.A0+300*p.Cv+30*Cp+30*compressionBits p.H+20*bitLength p.N+
      20*bitLength p.T+4*bitLength (1799+2*p.N)+100000 := by
  have hdb : denominatorBits p≤917+bitLength p.N+bitLength p.T+compressionBits p.H+3*Cp := by
    unfold denominatorBits; rw [hCp]; dsimp only; omega
  have hdb2 : 3*Cp≤denominatorBits p := denominator_projected p Cp hCp
  unfold squeezePower referenceRequirement rootRequirement virtualRequirement guardRequirement
    domainRequirement neighborhoodRequirement determinantRequirement supportRequirement
    determinantBits gammaExponent ceilDiv virtualGapExponent rowGapExponent reliefExponent
  rw [hBg, hm]
  have hL := (source_parameters p.H).2.2.1
  generalize bitLength p.N = LN at *
  generalize bitLength p.T = LT at *
  generalize bitLength (1799+2*p.N) = LF at *
  generalize compressionBits p.H = L at *
  generalize denominatorBits p = db at *
  generalize p.A = A at *
  generalize p.A0 = A0 at *
  generalize p.Cv = Cv at *
  generalize p.H = H at *
  refine Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_,
    Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩ <;> omega

theorem bitLength_le_self (n : Nat) : bitLength n≤n := by
  unfold bitLength
  by_cases h : n=0
  · simp [h]
  · simp only [h, ↓reduceIte]
    have := (Nat.log2_lt h).mpr (Nat.lt_pow_self (n:=n) (a:=2) (by decide))
    omega

theorem bitLength_le_of_lt (n m : Nat) (h : n<2^m) : bitLength n≤m := by
  unfold bitLength
  by_cases h0 : n=0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have := (Nat.log2_lt h0).mpr h
    omega

/-- **Bit size of `k`** in terms of the schedule inputs. -/
theorem squeezeExp_le (src : BinarySource.Source) (H A A0 Cv Cp : Nat) :
    squeezeExp src H A A0 Cv Cp≤A+A0+300*Cv+30*Cp+30*compressionBits H+
      20*bitLength (sourceN src)+20*bitLength (sourceT src)+
      4*bitLength (1799+2*sourceN src)+100000 :=
  squeezePower_le (scheduleOf src H A A0 Cv Cp) Cp rfl rfl rfl

/-- **Bit size of `k`** in terms of the source length, `H` and the certificate inputs. -/
theorem squeezeExp_le_length {x : _} (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (H A A0 Cv Cp : Nat) :
    squeezeExp src H A A0 Cv Cp≤A+A0+300*Cv+30*Cp+16350*H+1000*x.length+300000 := by
  have hk := squeezeExp_le src H A A0 Cv Cp
  obtain ⟨_,_,hN,hT⟩ := sourceN_eq src hx
  have hLN := bitLength_le_self (sourceN src)
  have hLT : bitLength (sourceT src)≤2*sourceN src := by
    apply bitLength_le_of_lt
    rw [Nat.pow_mul]; exact hT
  have hLF := bitLength_le_self (1799+2*sourceN src)
  have hL := (source_parameters H).2.2.1
  omega

/-- The baseline precision is linear in the source length. -/
theorem precision_le_length {x : _} (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) :
    baselinePrecision (sourceT src)≤2048+192*x.length := by
  obtain ⟨_,_,hN,hT⟩ := sourceN_eq src hx
  have hLT : bitLength (sourceT src)≤2*sourceN src := by
    apply bitLength_le_of_lt
    rw [Nat.pow_mul]; exact hT
  unfold baselinePrecision
  omega

/-- Every selected baseline relief is a dyadic `s/2^p` with `s < 2^p`, `p = 2048+8 bitlen T`
(so its numerator and denominator have at most `p+1` bits). -/
theorem baselineRelief_dyadic (i T : Nat) (hT : 1≤T) :
    ∃ s : Nat, baselineRelief i T=(s:Rat)/power (baselinePrecision T) ∧
      s<2^(baselinePrecision T) := by
  have hb := (baseline_box i T hT).2
  refine ⟨Nat.sqrt (((baselineFactor i*desired i T).num.natAbs <<<
      (2*baselinePrecision T))/(baselineFactor i*desired i T).den), ?_, ?_⟩
  · unfold baselineRelief
    rw [SourceRounding.floorSqrt_literal]
    rfl
  · unfold boxCoord baselineRelief at hb
    rw [SourceRounding.floorSqrt_literal] at hb
    generalize Nat.sqrt (((baselineFactor i*desired i T).num.natAbs <<<
      (2*baselinePrecision T))/(baselineFactor i*desired i T).den) = s at hb ⊢
    generalize baselinePrecision T = p at hb ⊢
    apply Classical.byContradiction
    intro hn
    have hs : 2^p≤s := by omega
    have hsq : ((2^p:Nat):Rat)≤(s:Rat) := by exact_mod_cast hs
    have hP : (0:Rat)<(2:Rat)^p := Rat.pow_pos (by decide)
    have e : ((2^p:Nat):Rat)=(2:Rat)^p := by simp
    rw [e] at hsq
    have h1 : 1≤(s:Rat)/(2:Rat)^p := by
      have := Rat.mul_le_mul_of_nonneg_right hsq (Rat.le_of_lt (Rat.inv_pos.mpr hP))
      rwa [Rat.mul_inv_cancel _ (by grind), ← Rat.div_def] at this
    have h2 := power_one_le 350
    have h3 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (power_pos 350))
    grind

/-- Size of `epsilon`: its denominator is at most `2^(100000 + 4 bitlen(N+1) + 4 bitlen T)`. -/
theorem reliefEpsilon_size (N T : Nat) :
    reliefEpsilon N T=1/(power 100000*(((N+1)^4*T^4 : Nat):Rat)) ∧
    (N+1)^4*T^4≤2^(4*bitLength (N+1)+4*bitLength T) := by
  refine ⟨rfl, ?_⟩
  have h1 := Nat.pow_le_pow_left (bitLength_upper (N+1)) 4
  have h2 := Nat.pow_le_pow_left (bitLength_upper T) 4
  rw [← Nat.pow_mul, Nat.mul_comm (bitLength (N+1)) 4] at h1
  rw [← Nat.pow_mul, Nat.mul_comm (bitLength T) 4] at h2
  rw [Nat.pow_add]
  exact Nat.mul_le_mul h1 h2

/-- Size of `rho`: `1/(2^768 T)` with `T ≤ 2^bitlen T`. -/
theorem upperRelief_size (T : Nat) :
    upperRelief T=1/(power 768*(T:Rat)) ∧ T≤2^(bitLength T) := ⟨rfl, bitLength_upper T⟩

end ConvexUnfolding.SectionI.ReliefSelection
