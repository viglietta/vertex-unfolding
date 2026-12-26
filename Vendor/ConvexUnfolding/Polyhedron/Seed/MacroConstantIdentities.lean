module

public import ConvexUnfolding.Polyhedron.Seed.MacroPrimitiveData
public import ConvexUnfolding.Polyhedron.RawCircuitTrace

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Integer certificates for the fixed horizontal macro seed coefficients. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroConstantIdentities
open Lean.Grind
open ConvexUnfolding.SectionC.RawCircuitTrace
open ConvexUnfolding.SectionC.CircuitPattern
open ConvexUnfolding.SectionC.MacroPrimitiveData
open ConvexUnfolding.SectionC.MacroCircuitData (program)

theorem divide_one (a : Rat) : a/1=a := by grind

def raw14 : Fraction := ⟨1,2⟩
theorem raw14_valid : raw14.Valid := by change (2:Int)≠0; decide +kernel
theorem raw14_value : raw14.value=((1 / 2):Rat) := by
  simp only [raw14,Fraction.value,Rat.divInt_eq_div,Rat.intCast_ofNat]

theorem register14 (u : Rat) (V : Nat → Rat) (hL : Layout program u V) : V 14=raw14.value :=
  (hL 14 (.constant (1 / 2)) constant_14).trans raw14_value.symm

def raw17 : Fraction := ⟨664613997892457936451903530140172289,1329227995784915872903807060280344576⟩
theorem raw17_valid : raw17.Valid := by change (1329227995784915872903807060280344576:Int)≠0; decide +kernel
theorem raw17_value : raw17.value=((664613997892457936451903530140172289 / 1329227995784915872903807060280344576):Rat) := by
  simp only [raw17,Fraction.value,Rat.divInt_eq_div,Rat.intCast_ofNat]

theorem register17 (u : Rat) (V : Nat → Rat) (hL : Layout program u V) : V 17=raw17.value :=
  (hL 17 (.constant (664613997892457936451903530140172289 / 1329227995784915872903807060280344576)) constant_17).trans raw17_value.symm

def raw24 : Fraction := ⟨181855033772007881667399427601533286507615722521269660031525206908436720194760454594174303136047789876909707858786710148435323716848575922471486852665,90927516886003940833699713800766643527566510269194291502442539045833027705398092851932812247479974043058811073464715545576993846852637124667114520576⟩
theorem raw24_valid : raw24.Valid := by change (90927516886003940833699713800766643527566510269194291502442539045833027705398092851932812247479974043058811073464715545576993846852637124667114520576:Int)≠0; decide +kernel
theorem raw24_value : raw24.value=((181855033772007881667399427601533286507615722521269660031525206908436720194760454594174303136047789876909707858786710148435323716848575922471486852665 / 90927516886003940833699713800766643527566510269194291502442539045833027705398092851932812247479974043058811073464715545576993846852637124667114520576):Rat) := by
  simp only [raw24,Fraction.value,Rat.divInt_eq_div,Rat.intCast_ofNat]

theorem register24 (u : Rat) (V : Nat → Rat) (hL : Layout program u V) : V 24=raw24.value :=
  (hL 24 (.constant (181855033772007881667399427601533286507615722521269660031525206908436720194760454594174303136047789876909707858786710148435323716848575922471486852665 / 90927516886003940833699713800766643527566510269194291502442539045833027705398092851932812247479974043058811073464715545576993846852637124667114520576)) constant_24).trans raw24_value.symm

def raw36 : Fraction := ⟨(-1361129467683753853853498429727072845823),1361129467683753853853498429727072846848⟩
theorem raw36_valid : raw36.Valid := by change (1361129467683753853853498429727072846848:Int)≠0; decide +kernel
theorem raw36_value : raw36.value=(((-1361129467683753853853498429727072845823) / 1361129467683753853853498429727072846848):Rat) := by
  simp only [raw36,Fraction.value,Rat.divInt_eq_div,Rat.intCast_neg,Rat.intCast_ofNat]

theorem register36 (u : Rat) (V : Nat → Rat) (hL : Layout program u V) : V 36=raw36.value :=
  (hL 36 (.constant ((-1361129467683753853853498429727072845823) / 1361129467683753853853498429727072846848)) constant_36).trans raw36_value.symm

def raw41 : Fraction := ⟨294474510796397388263882916790486419304364303776830875202412262868385792,294474510796397388263882916790486419969194647371727762805504563688942251⟩
theorem raw41_valid : raw41.Valid := by change (294474510796397388263882916790486419969194647371727762805504563688942251:Int)≠0; decide +kernel
theorem raw41_value : raw41.value=((294474510796397388263882916790486419304364303776830875202412262868385792 / 294474510796397388263882916790486419969194647371727762805504563688942251):Rat) := by
  simp only [raw41,Fraction.value,Rat.divInt_eq_div,Rat.intCast_ofNat]

theorem register41 (u : Rat) (V : Nat → Rat) (hL : Layout program u V) : V 41=raw41.value :=
  (hL 41 (.constant (294474510796397388263882916790486419304364303776830875202412262868385792 / 294474510796397388263882916790486419969194647371727762805504563688942251)) constant_41).trans raw41_value.symm

theorem gradient_checked : checkFraction raw24 ((raw36.mul raw36).add (raw41.mul raw41))=true := by
  decide +kernel

theorem tangent_checked : checkFraction ((raw36.mul raw14).add (raw41.mul raw17)) ⟨0,1⟩=true := by
  decide +kernel

theorem gradient_identity : raw24.value=raw36.value*raw36.value+raw41.value*raw41.value := by
  have h := (checkFraction_sound _ _ gradient_checked).2.2
  rewrite [add_value _ _ (mul_valid _ _ raw36_valid raw36_valid) (mul_valid _ _ raw41_valid raw41_valid),
    mul_value,mul_value] at h
  exact h

theorem tangent_identity : raw36.value*raw14.value+raw41.value*raw17.value=0 := by
  have h := (checkFraction_sound _ _ tangent_checked).2.2
  rewrite [add_value _ _ (mul_valid _ _ raw36_valid raw14_valid) (mul_valid _ _ raw41_valid raw17_valid),
    mul_value,mul_value] at h
  exact h.trans (Rat.zero_divInt 1)

theorem horizontal0_parameters (u : Rat) (V : Nat → Rat) (hL : Layout program u V) :
    V 24=V 36*V 36+V 41*V 41 ∧ V 36*V 14+V 41*V 17=0 := by
  rewrite [register24 u V hL,register36 u V hL,register41 u V hL,
    register14 u V hL,register17 u V hL]
  exact ⟨gradient_identity,tangent_identity⟩

end ConvexUnfolding.SectionC.MacroConstantIdentities
