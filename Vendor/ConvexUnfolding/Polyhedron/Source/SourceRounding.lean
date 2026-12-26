module

public import ConvexUnfolding.Polyhedron.Source.SourcePlacement
public import Init.Data.Nat.Sqrt.Lemmas

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Exact integer square-root rounding used by floor_sqrt.
The rounded integer is the actual Nat.sqrt of the actual integer quotient;
the square/error inequalities are derived, not supplied certificates. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceRounding
open Lean.Grind
open CircuitBounds DyadicBounds

def floorRoot (a d c : Nat) : Nat := Nat.sqrt (a*c*c/d)
def rounded (a d c : Nat) : Rat := (floorRoot a d c:Rat)/(c:Rat)

theorem floorRoot_integer_bounds (a d c : Nat) (hd : 0<d) :
    floorRoot a d c*floorRoot a d c*d≤a*c*c ∧
    a*c*c<(floorRoot a d c+1)*(floorRoot a d c+1)*d := by
  have hlo := Nat.sqrt_le (a*c*c/d)
  have hhi := Nat.lt_succ_sqrt (a*c*c/d)
  have hlo' := Nat.mul_le_mul_right d hlo
  have hdiv := Nat.div_mul_le_self (a*c*c) d
  have hupper := Nat.lt_mul_div_succ (a*c*c) hd
  have hhi' := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hhi)
  unfold floorRoot
  constructor
  · exact Nat.le_trans hlo' hdiv
  · grind

theorem integer_square_bounds_rat (a d c r : Nat) (hd : 0<d) (hc : 0<c)
    (hlo : r*r*d≤a*c*c) (hhi : a*c*c<(r+1)*(r+1)*d) :
    ((r:Rat)/(c:Rat))*((r:Rat)/(c:Rat))≤(a:Rat)/(d:Rat) ∧
    (a:Rat)/(d:Rat)<((r:Rat)/(c:Rat)+1/(c:Rat))*((r:Rat)/(c:Rat)+1/(c:Rat)) := by
  have hdq : 0<(d:Rat) := Rat.natCast_pos.mpr hd
  have hcq : 0<(c:Rat) := Rat.natCast_pos.mpr hc
  have hden := Rat.mul_pos (Rat.mul_pos hdq hcq) hcq
  have hi := inverse_positive ((d:Rat)*(c:Rat)*(c:Rat)) hden
  have hlow : (r:Rat)*(r:Rat)*(d:Rat)≤(a:Rat)*(c:Rat)*(c:Rat) := by
    simpa only [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr hlo
  have hhigh : (a:Rat)*(c:Rat)*(c:Rat)<((r:Rat)+1)*((r:Rat)+1)*(d:Rat) := by
    simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using
      Rat.natCast_lt_natCast.mpr hhi
  have hnlo : 0≤(a:Rat)*(c:Rat)*(c:Rat)-(r:Rat)*(r:Rat)*(d:Rat) := by grind
  have hnhi : 0<((r:Rat)+1)*((r:Rat)+1)*(d:Rat)-(a:Rat)*(c:Rat)*(c:Rat) := by grind
  have hp := Rat.mul_nonneg hnlo (Rat.le_of_lt hi)
  have hq := Rat.mul_pos hnhi hi
  have ed : (d:Rat)≠0 := by grind
  have ec : (c:Rat)≠0 := by grind
  have edc : (d:Rat)*(c:Rat)*(c:Rat)≠0 := by grind
  have elow :
      ((a:Rat)*(c:Rat)*(c:Rat)-(r:Rat)*(r:Rat)*(d:Rat))*(1/((d:Rat)*(c:Rat)*(c:Rat)))=
        (a:Rat)/(d:Rat)-((r:Rat)/(c:Rat))*((r:Rat)/(c:Rat)) := by grind
  have ehigh :
      (((r:Rat)+1)*((r:Rat)+1)*(d:Rat)-(a:Rat)*(c:Rat)*(c:Rat))*(1/((d:Rat)*(c:Rat)*(c:Rat)))=
        ((r:Rat)/(c:Rat)+1/(c:Rat))*((r:Rat)/(c:Rat)+1/(c:Rat))-(a:Rat)/(d:Rat) := by grind
  rw [elow] at hp
  rw [ehigh] at hq
  grind

/-- The actual downward-rounded root lies below the square root, and the
next rational grid point lies strictly above it. No real square-root library
or completeness axiom is needed for this exact rational statement. -/
theorem rounded_square_bounds (a d c : Nat) (hd : 0<d) (hc : 0<c) :
    0≤rounded a d c ∧ rounded a d c*rounded a d c≤(a:Rat)/(d:Rat) ∧
      (a:Rat)/(d:Rat)<(rounded a d c+1/(c:Rat))*(rounded a d c+1/(c:Rat)) := by
  have hb := floorRoot_integer_bounds a d c hd
  have hs := integer_square_bounds_rat a d c (floorRoot a d c) hd hc hb.1 hb.2
  have hnonneg : 0≤(floorRoot a d c:Rat) := Rat.natCast_nonneg
  have hcq : 0<(c:Rat) := Rat.natCast_pos.mpr hc
  have hi := inverse_positive (c:Rat) hcq
  have hp := Rat.mul_nonneg hnonneg (Rat.le_of_lt hi)
  refine ⟨?_,hs⟩
  unfold rounded
  grind

theorem rounded_error (a d c : Nat) (hd : 0<d) (hc : 0<c) :
    0≤(a:Rat)/(d:Rat)-rounded a d c*rounded a d c ∧
    (a:Rat)/(d:Rat)-rounded a d c*rounded a d c<
      2*rounded a d c/(c:Rat)+1/((c:Rat)*(c:Rat)) := by
  have h := rounded_square_bounds a d c hd hc
  have hcq : (c:Rat)≠0 := by intro hz; have := Rat.natCast_eq_zero_iff.mp hz; omega
  have hdq : (d:Rat)≠0 := by intro hz; have := Rat.natCast_eq_zero_iff.mp hz; omega
  have he : (rounded a d c+1/(c:Rat))*(rounded a d c+1/(c:Rat))-
      rounded a d c*rounded a d c=2*rounded a d c/(c:Rat)+1/((c:Rat)*(c:Rat)) := by grind
  rw [←he]
  grind

/-- A single exact threshold proves that the computed rounded relief is
strictly positive; a separate successful validation flag is unnecessary. -/
theorem rounded_positive (a d c : Nat) (hd : 0<d) (hc : 0<c)
    (hlarge : d≤a*c*c) : 0<rounded a d c := by
  have hq : 1≤a*c*c/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hlarge)
  have hbound := Nat.lt_succ_sqrt (a*c*c/d)
  have hr : 0<floorRoot a d c := by
    unfold floorRoot
    by_cases hz : Nat.sqrt (a*c*c/d)=0
    · rw [hz] at hbound
      change a*c*c/d<1 at hbound
      omega
    · exact Nat.pos_of_ne_zero hz
  have hrq : 0<(floorRoot a d c:Rat) := Rat.natCast_pos.mpr hr
  have hcq : 0<(c:Rat) := Rat.natCast_pos.mpr hc
  have hi := inverse_positive (c:Rat) hcq
  have hp := Rat.mul_pos hrq hi
  unfold rounded
  grind

theorem nonnegative_fraction (q : Rat) (hq : 0≤q) :
    (q.num.natAbs:Rat)/(q.den:Rat)=q := by
  have hn : 0≤q.num := Rat.num_nonneg.mpr hq
  have he : (q.num.natAbs:Int)=q.num := Int.natAbs_of_nonneg hn
  have heq : (q.num.natAbs:Rat)=(q.num:Rat) := by
    have h := congrArg (fun z : Int => (z:Rat)) he
    simpa only [Rat.intCast_natCast] using h
  rw [heq,←Rat.mkRat_eq_div,Rat.mkRat_self]

def floorSqrt (q : Rat) (bits : Nat) : Rat :=
  rounded q.num.natAbs q.den (2^bits)

/-- Literal bit-shift, integer division and integer square root of the
inherited Python operation. For nonnegative q, natAbs is its actual numerator. -/
theorem floorSqrt_literal (q : Rat) (bits : Nat) :
    floorSqrt q bits=
      (Nat.sqrt ((q.num.natAbs <<< (2*bits))/q.den):Rat)/(2:Rat)^bits := by
  have hp : 2^(2*bits)=(2^bits:Nat)*2^bits := by
    rw [show 2*bits=bits+bits by omega,Nat.pow_add]
  unfold floorSqrt rounded floorRoot
  simp only [Nat.shiftLeft_eq,hp,Rat.natCast_pow,Rat.natCast_ofNat]
  congr 3
  grind

theorem floorSqrt_bounds (q : Rat) (bits : Nat) (hq : 0≤q) :
    0≤floorSqrt q bits ∧ floorSqrt q bits*floorSqrt q bits≤q ∧
      q<(floorSqrt q bits+1/(2:Rat)^bits)*(floorSqrt q bits+1/(2:Rat)^bits) := by
  have hd : 0<q.den := Nat.pos_of_ne_zero q.den_nz
  have hc : 0<(2:Nat)^bits := Nat.pow_pos (by decide)
  have h := rounded_square_bounds q.num.natAbs q.den (2^bits) hd hc
  simpa only [floorSqrt,nonnegative_fraction q hq,Rat.natCast_pow,Rat.natCast_ofNat] using h

theorem floorSqrt_error (q : Rat) (bits : Nat) (hq : 0≤q) :
    0≤q-floorSqrt q bits*floorSqrt q bits ∧
      q-floorSqrt q bits*floorSqrt q bits<
        2*floorSqrt q bits/(2:Rat)^bits+1/((2:Rat)^bits*(2:Rat)^bits) := by
  have hd : 0<q.den := Nat.pos_of_ne_zero q.den_nz
  have hc : 0<(2:Nat)^bits := Nat.pow_pos (by decide)
  have h := rounded_error q.num.natAbs q.den (2^bits) hd hc
  simpa only [floorSqrt,nonnegative_fraction q hq,Rat.natCast_pow,Rat.natCast_ofNat] using h

theorem floorSqrt_positive (q : Rat) (bits : Nat)
    (hlarge : q.den≤q.num.natAbs*2^bits*2^bits) : 0<floorSqrt q bits :=
  rounded_positive q.num.natAbs q.den (2^bits) (Nat.pos_of_ne_zero q.den_nz)
    (Nat.pow_pos (by decide)) hlarge

theorem floorSqrt_le_one (q : Rat) (bits : Nat) (hq : 0≤q) (hq1 : q≤1) :
    floorSqrt q bits≤1 := by
  have hb := floorSqrt_bounds q bits hq
  by_cases h : floorSqrt q bits≤1
  · exact h
  · have hroot : 1<floorSqrt q bits := by grind
    have hp : 0<floorSqrt q bits := by grind
    have hs := Rat.mul_lt_mul_of_pos_right hroot hp
    grind

/-- The actual squared-root error needs only three grid units when q≤1.
This is the uniform bound used to terminate the source relief search. -/
theorem floorSqrt_unit_error (q : Rat) (bits : Nat) (hq : 0≤q) (hq1 : q≤1) :
    0≤q-floorSqrt q bits*floorSqrt q bits ∧
      q-floorSqrt q bits*floorSqrt q bits<3/(2:Rat)^bits := by
  have he := floorSqrt_error q bits hq
  have hr := floorSqrt_le_one q bits hq hq1
  have hvpos : 0<1/(2:Rat)^bits := radius_pos bits
  have hvle : 1/(2:Rat)^bits≤1 := radius_le_one bits
  have hprod := Rat.mul_nonneg (show 0≤1-floorSqrt q bits by grind) (Rat.le_of_lt hvpos)
  have hsquare := Rat.mul_nonneg (show 0≤1-1/(2:Rat)^bits by grind) (Rat.le_of_lt hvpos)
  have hp : (2:Rat)^bits≠0 := power_ne_zero bits
  have hpow : ((2:Rat)^bits)*((2:Rat)^bits)≠0 := by grind
  have hid : (1/(2:Rat)^bits)*(1/(2:Rat)^bits)=1/((2:Rat)^bits*(2:Rat)^bits) := by grind
  exact ⟨he.1,by grind⟩

/-- Division by the positive reference birth factor gives the actual error
of its computed initial curvature. -/
theorem initial_curvature_error (factor wanted : Rat) (bits : Nat)
    (hf : 0<factor) (hw : 0≤wanted) (hq1 : factor*wanted≤1) :
    0≤wanted-floorSqrt (factor*wanted) bits*floorSqrt (factor*wanted) bits/factor ∧
    wanted-floorSqrt (factor*wanted) bits*floorSqrt (factor*wanted) bits/factor<
      3/((2:Rat)^bits*factor) := by
  have hq := Rat.mul_nonneg (Rat.le_of_lt hf) hw
  have he := floorSqrt_unit_error (factor*wanted) bits hq hq1
  have hinv := inverse_positive factor hf
  have hnonnegative := Rat.mul_nonneg he.1 (Rat.le_of_lt hinv)
  have hstrict := Rat.mul_lt_mul_of_pos_right he.2 hinv
  have hfnz : factor≠0 := by grind
  generalize floorSqrt (factor*wanted) bits=r at *
  generalize (2:Rat)^bits=c at *
  have herr : (factor*wanted-r*r)*(1/factor)=wanted-r*r/factor := by
    simp only [Rat.div_def,Rat.one_mul,Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul]
    rw [Rat.mul_comm factor wanted,Rat.mul_assoc,Rat.mul_inv_cancel factor hfnz,Rat.mul_one]
  have hscale : 3/c*(1/factor)=3/(c*factor) := by
    simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
    rw [Rat.mul_assoc,Rat.mul_comm (c⁻¹) (factor⁻¹)]
  rw [herr] at hnonnegative hstrict
  rw [hscale] at hstrict
  exact ⟨hnonnegative,hstrict⟩

/-- A computed precision threshold from the actual positive factor and
tolerance. The three-bit reserve makes the strict error inequality uniform. -/
def requiredBits (factor tolerance : Rat) : Nat :=
  reciprocalExponent (factor*tolerance)+3

theorem rounding_scale_lt (factor tolerance : Rat) (bits : Nat)
    (hf : 0<factor) (ht : 0<tolerance)
    (hbits : requiredBits factor tolerance≤bits) :
    3/((2:Rat)^bits*factor)<tolerance := by
  have hft := Rat.mul_pos hf ht
  have hnz : factor*tolerance≠0 := by grind
  have hlower := reciprocal_lower_bound (factor*tolerance) hnz
  have hrpos := radius_pos (reciprocalExponent (factor*tolerance))
  have hl : radius (reciprocalExponent (factor*tolerance))≤factor*tolerance := by grind
  have hm := radius_mono (requiredBits factor tolerance) bits hbits
  have hstep : radius (requiredBits factor tolerance)=
      radius (reciprocalExponent (factor*tolerance))/8 := by
    unfold requiredBits
    rw [show reciprocalExponent (factor*tolerance)+3=
      ((reciprocalExponent (factor*tolerance)+1)+1)+1 by omega]
    rw [radius_successor,radius_successor,radius_successor]
    grind
  have hm3 := Rat.mul_le_mul_of_nonneg_left hm (show (0:Rat)≤3 by decide)
  have hsmall : 3*radius bits<factor*tolerance := by
    rw [hstep] at hm3
    grind
  have hinv := inverse_positive factor hf
  have hs := Rat.mul_lt_mul_of_pos_right hsmall hinv
  have hfnz : factor≠0 := by grind
  have herr : (3*radius bits)*(1/factor)=3/((2:Rat)^bits*factor) := by
    unfold radius power
    simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
    rw [Rat.mul_assoc,Rat.mul_comm (((2:Rat)^bits)⁻¹) (factor⁻¹)]
  have hcancel : (factor*tolerance)*(1/factor)=tolerance := by
    simp only [Rat.div_def,Rat.one_mul]
    rw [Rat.mul_comm factor tolerance,Rat.mul_assoc,
      Rat.mul_inv_cancel factor hfnz,Rat.mul_one]
  rw [herr,hcancel] at hs
  exact hs

/-- Sufficient precision is established from rational bit lengths, rather
than supplied as a successful numerical error check. -/
theorem initial_curvature_error_lt (factor wanted tolerance : Rat) (bits : Nat)
    (hf : 0<factor) (hw : 0≤wanted) (hq1 : factor*wanted≤1)
    (ht : 0<tolerance) (hbits : requiredBits factor tolerance≤bits) :
    0≤wanted-floorSqrt (factor*wanted) bits*floorSqrt (factor*wanted) bits/factor ∧
    wanted-floorSqrt (factor*wanted) bits*floorSqrt (factor*wanted) bits/factor<tolerance := by
  have he := initial_curvature_error factor wanted bits hf hw hq1
  have hs := rounding_scale_lt factor tolerance bits hf ht hbits
  exact ⟨he.1,by grind⟩

end ConvexUnfolding.SectionC.SourceRounding
