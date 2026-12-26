module

public import ConvexUnfolding.Polyhedron.RationalCircuitIdentities

/-!
# First-jet cancellation in the actual arbitrary-relief stellar scalar circuit

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The actual `D,X,T,z,Z,slope` formulas are evaluated in exact rational first jets.
This is an algebraic result. The input normal/area jet identities must still be
derived from the parent geometric circuit in the global construction, and the
real differentiability/domain interpretation is not supplied by this module.
-/

@[expose] public section

namespace ConvexUnfolding.SectionB.StellarFirstJet

open Lean.Grind RationalCircuitIdentities

/-- Scalar state of one actual `stellar_step` side. -/
structure ScalarSide where
  D : Jet
  X : Jet
  T : Jet
  z : Jet
  Z : Jet
  slope : Jet
  deriving Repr

/-- A literal port of the side arithmetic in the reference program.
The input `K` is `ey*a-ex*b`; `q` is the physical edge squared length.
The relief R is arbitrary and fixed as the squeeze parameter varies. -/
def side (beta R : Rat) (A c K q : Jet) : ScalarSide :=
  let u := Jet.parameter
  let D := ((Jet.constant beta).mul A).add (((Jet.constant R).mul u).mul K)
  let X := (((u.mul (Jet.constant (R*R))).mul q).mul (c.mul c)).div (D.mul D)
  let T := (c.div ((Jet.constant 2).mul D)).mul
    ((Jet.constant 1).add ((X.div (Jet.constant 4)).neg))
  let z := ((((q.mul u).mul (Jet.constant (R*R))).mul T).mul T)
  let Z := (((Jet.constant 1).add z.neg).mul c).add
    (((((Jet.constant 2).mul u).mul (Jet.constant R)).mul T).mul K).neg
  let slope := (((Jet.constant 2).mul T).mul A).div Z
  ⟨D,X,T,z,Z,slope⟩

/-- Explicit zero/first jets for the four correction scalars. -/
theorem scalar_first_jets (beta R G2 : Rat) (A c K q : Jet)
    (hb : beta ≠ 0) (hA : A.value ≠ 0)
    (hc : c.value*c.value=1)
    (hAd : A.slope=(G2/2)*A.value)
    (hcd : c.slope=(-G2/2)*c.value) :
    let out := side beta R A c K q
    let rK := R*K.value/(beta*A.value)
    let chi := R*R*q.value/(beta*beta*A.value*A.value)
    out.T.value=c.value/(2*beta*A.value) ∧
    out.T.slope=(-G2-rK-chi/4)*out.T.value ∧
    out.Z.value=c.value ∧
    out.Z.slope=(-G2/2-rK-chi/4)*out.Z.value := by
  dsimp only
  have hc0 : c.value≠0 := by grind
  have hD : (side beta R A c K q).D.value=beta*A.value := by
    simp [side,Jet.add,Jet.mul,Jet.constant,Jet.parameter] <;> grind
  have hDd : (side beta R A c K q).D.slope=
      beta*(G2/2)*A.value+R*K.value := by
    simp only [side,Jet.add,Jet.mul,Jet.constant,Jet.parameter]
    grind
  have hX : (side beta R A c K q).X.value=0 := by
    simp [side,Jet.add,Jet.mul,Jet.div,Jet.inv,Jet.constant,Jet.parameter]
  have hXd : (side beta R A c K q).X.slope=
      R*R*q.value/(beta*beta*A.value*A.value) := by
    simp only [side,Jet.add,Jet.mul,Jet.div,Jet.inv,Jet.constant,Jet.parameter]
    grind
  have hTv : (side beta R A c K q).T.value=c.value/(2*beta*A.value) := by
    simp only [side,Jet.add,Jet.mul,Jet.div,Jet.inv,Jet.neg,Jet.constant,Jet.parameter]
    grind
  have hTd : (side beta R A c K q).T.slope=
      (-G2-R*K.value/(beta*A.value)-
        (R*R*q.value/(beta*beta*A.value*A.value))/4)*
      (side beta R A c K q).T.value := by
    simp only [side,Jet.add,Jet.mul,Jet.div,Jet.inv,Jet.neg,Jet.constant,Jet.parameter,
      Rat.zero_mul,Rat.mul_zero,Rat.add_zero,Rat.zero_add,Rat.one_mul,Rat.mul_one,Rat.neg_zero,
      Rat.div_def,Rat.inv_mul_rev] at *
    grind
  have hZv : (side beta R A c K q).Z.value=c.value := by
    simp [side,Jet.add,Jet.mul,Jet.div,Jet.inv,Jet.neg,Jet.constant,Jet.parameter] <;> grind
  have hZd : (side beta R A c K q).Z.slope=
      (-G2/2-R*K.value/(beta*A.value)-
        (R*R*q.value/(beta*beta*A.value*A.value))/4)*
      (side beta R A c K q).Z.value := by
    simp only [side,Jet.add,Jet.mul,Jet.div,Jet.inv,Jet.neg,Jet.constant,Jet.parameter,
      Rat.zero_mul,Rat.mul_zero,Rat.add_zero,Rat.zero_add,Rat.one_mul,Rat.mul_one,Rat.neg_zero,
      Rat.div_def,Rat.inv_mul_rev] at *
    grind
  exact ⟨hTv,hTd,hZv,hZd⟩

/-- Constant scaling commutes with the exact quotient-jet slope. -/
theorem constant_product_div_slope (k : Rat) (T A Z : Jet) :
    ((((Jet.constant k).mul T).mul A).div Z).slope =
      k*((T.mul A).div Z).slope := by
  unfold Jet.div Jet.mul Jet.inv Jet.constant
  grind

/-- The actual corrected stellar slope is reference-exact with zero first jet.
There is no division by R and no uniform-relief hypothesis. -/
theorem slope_reference_and_zero (beta R G2 : Rat) (A c K q : Jet)
    (hb : beta ≠ 0) (hA : A.value ≠ 0)
    (hc : c.value*c.value=1)
    (hAd : A.slope=(G2/2)*A.value)
    (hcd : c.slope=(-G2/2)*c.value) :
    (side beta R A c K q).slope.value=1/beta ∧
      (side beta R A c K q).slope.slope=0 := by
  obtain ⟨hTv,hTd,hZv,hZd⟩ := scalar_first_jets beta R G2 A c K q hb hA hc hAd hcd
  have hc0 : c.value≠0 := by grind
  have hz0 : (side beta R A c K q).Z.value≠0 := by rw [hZv]; exact hc0
  have heq : (side beta R A c K q).slope =
      (((Jet.constant 2).mul (side beta R A c K q).T).mul A).div
        (side beta R A c K q).Z := rfl
  rw [heq]
  constructor
  · unfold Jet.div Jet.mul Jet.inv Jet.constant
    rw [hTv,hZv]
    change 2*(c.value/(2*beta*A.value))*A.value*(1/c.value)=1/beta
    have he : 2*beta*A.value=2*(beta*A.value) := by grind
    rw [he]
    simpa only [Rat.div_def,Rat.one_mul] using
      (stellar_reference beta A.value c.value hb hA hc).1
  · rw [constant_product_div_slope]
    have hzero := stellar_slope_zero_jet
      (side beta R A c K q).T A (side beta R A c K q).Z G2
      (R*K.value/(beta*A.value)) (R*R*q.value/(beta*beta*A.value*A.value))
      hz0 hTd hAd hZd
    rw [hzero]
    grind

end ConvexUnfolding.SectionB.StellarFirstJet
