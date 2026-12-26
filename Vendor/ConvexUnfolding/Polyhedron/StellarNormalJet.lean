module

public import ConvexUnfolding.Polyhedron.StellarBirthJet

/-!
# Emitted stellar normals preserve the exact first-jet invariant

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

This closes the local normal-output obligation left by the apex theorem.
The calculation uses each birth's own arbitrary rational relief.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.StellarNormalJet
open Lean.Grind
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionB.StellarFirstJet
open ConvexUnfolding.SectionB.StellarBirthJet

/-- Algebraic invariant of a scaled unit normal through stationary vertices. -/
def NormalForm (n : J3) : Prop :=
  n.z.value*n.z.value=1 ∧
  n.x.slope=(-gradientSquare n/2)*n.x.value ∧
  n.y.slope=(-gradientSquare n/2)*n.y.value ∧
  n.z.slope=(-gradientSquare n/2)*n.z.value

def emittedNormal (edge normal : J3) (R : Rat) (S : ScalarSide) : J3 :=
  let u := Jet.parameter
  let mx := (edge.y.mul normal.z).add ((u.mul edge.z).mul normal.y).neg
  let my := ((u.mul edge.z).mul normal.x).add (edge.x.mul normal.z).neg
  let oneMinusZ := (Jet.constant 1).add S.z.neg
  let twoRT := ((Jet.constant 2).mul (Jet.constant R)).mul S.T
  let den := (Jet.constant 1).add S.z
  ⟨((oneMinusZ.mul normal.x).add (twoRT.mul mx)).div den,
   ((oneMinusZ.mul normal.y).add (twoRT.mul my)).div den,
   S.Z.div den⟩

theorem normal_x_algebra (ex ey eh a b c k : Rat)
    (hc : c*c=1) (hi : ex*a+ey*b+eh*c=0) :
    let G := a*a+b*b
    let K := ey*a-ex*b
    let Q := ex*ex+ey*ey;
    -(k*k*Q/4)*a+(-G/2)*a+
      2*((-G-k*K-k*k*Q/4)*(k*c/2))*(ey*c)+
      2*(k*c/2)*((-G/2)*(ey*c)-eh*b)-
      (a+2*(k*c/2)*(ey*c))*(k*k*Q/4) =
      (-(G+2*k*K+k*k*Q)/2)*(a+k*ey) := by
  dsimp only
  grind

theorem normal_y_algebra (ex ey eh a b c k : Rat)
    (hc : c*c=1) (hi : ex*a+ey*b+eh*c=0) :
    let G := a*a+b*b
    let K := ey*a-ex*b
    let Q := ex*ex+ey*ey;
    -(k*k*Q/4)*b+(-G/2)*b+
      2*((-G-k*K-k*k*Q/4)*(k*c/2))*(-ex*c)+
      2*(k*c/2)*(eh*a+(G/2)*(ex*c))-
      (b+2*(k*c/2)*(-ex*c))*(k*k*Q/4) =
      (-(G+2*k*K+k*k*Q)/2)*(b-k*ex) := by
  dsimp only
  grind

/-- Reference and first-jet calculation for the actual emitted side normal. -/
theorem emitted_normal_reference_and_form (edge normal : J3) (beta R : Rat) (A : Jet)
    (hedge : Stationary edge) (hnormal : NormalForm normal)
    (hinc : (incidence edge normal).value=0)
    (hb : beta≠0) (hA : A.value≠0)
    (hAd : A.slope=(gradientSquare normal/2)*A.value) :
    let S := side beta R A normal.z (edgeK edge normal) (edgeQ edge)
    let out := emittedNormal edge normal R S
    let k := R/(beta*A.value)
    out.x.value=normal.x.value+k*edge.y.value ∧
    out.y.value=normal.y.value-k*edge.x.value ∧
    out.z.value=normal.z.value ∧ NormalForm out := by
  dsimp only
  let G := gradientSquare normal
  let K := (edgeK edge normal).value
  let Q := (edgeQ edge).value
  let k := R/(beta*A.value)
  let S := side beta R A normal.z (edgeK edge normal) (edgeQ edge)
  rcases hedge with ⟨hex,hey,hez⟩
  rcases hnormal with ⟨hc,hax,hay,hcz⟩
  have hK : K=edge.y.value*normal.x.value-edge.x.value*normal.y.value := by
    unfold K edgeK Jet.add Jet.mul Jet.neg
    grind
  have hQ : Q=edge.x.value*edge.x.value+edge.y.value*edge.y.value := by
    unfold Q edgeQ Jet.add Jet.mul Jet.parameter
    grind
  have hi : edge.x.value*normal.x.value+edge.y.value*normal.y.value+
      edge.z.value*normal.z.value=0 := hinc
  obtain ⟨hTv,hTd,hZv,hZd⟩ := scalar_first_jets beta R G A normal.z
    (edgeK edge normal) (edgeQ edge) hb hA hc hAd hcz
  change S.T.value=_ at hTv
  change S.T.slope=_ at hTd
  change S.Z.value=_ at hZv
  change S.Z.slope=_ at hZd
  have hrK : R*K/(beta*A.value)=k*K := by unfold k; grind
  have hchi : R*R*Q/(beta*beta*A.value*A.value)=k*k*Q := by
    unfold k
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind
  change S.T.slope=(-G-R*K/(beta*A.value)-(R*R*Q/(beta*beta*A.value*A.value))/4)*S.T.value at hTd
  rw [hrK,hchi] at hTd
  change S.Z.slope=(-G/2-R*K/(beta*A.value)-(R*R*Q/(beta*beta*A.value*A.value))/4)*S.Z.value at hZd
  rw [hrK,hchi,hZv] at hZd
  have hRT : R*S.T.value=k*normal.z.value/2 := by
    rw [hTv]
    unfold k
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind
  have hRTd : R*S.T.slope=(-G-k*K-k*k*Q/4)*(k*normal.z.value/2) := by
    rw [hTd]
    grind
  have hzdef : S.z=((((edgeQ edge).mul Jet.parameter).mul (Jet.constant (R*R))).mul S.T).mul S.T := rfl
  have hzv : S.z.value=0 := by
    rw [hzdef]
    simp only [Jet.mul,Jet.parameter,Jet.constant]
    grind
  have hzd : S.z.slope=k*k*Q/4 := by
    rw [hzdef]
    simp only [Jet.mul,Jet.parameter,Jet.constant]
    have hTv2 : R*R*S.T.value*S.T.value=k*k/4 := by grind
    simp only [Rat.zero_mul,Rat.mul_zero,Rat.zero_add,Rat.add_zero,Rat.one_mul,Rat.mul_one]
    change (Q*(R*R)*S.T.value)*S.T.value=k*k*Q/4
    grind
  let out := emittedNormal edge normal R S
  have hvx : out.x.value=normal.x.value+k*edge.y.value := by
    unfold out emittedNormal
    simp only [Jet.div,Jet.mul,Jet.inv,Jet.add,Jet.neg,Jet.constant,Jet.parameter]
    rw [hzv]
    grind
  have hvy : out.y.value=normal.y.value-k*edge.x.value := by
    unfold out emittedNormal
    simp only [Jet.div,Jet.mul,Jet.inv,Jet.add,Jet.neg,Jet.constant,Jet.parameter]
    rw [hzv]
    grind
  have hvz : out.z.value=normal.z.value := by
    unfold out emittedNormal
    simp only [Jet.div,Jet.mul,Jet.inv,Jet.add,Jet.neg,Jet.constant,Jet.parameter]
    rw [hzv,hZv]
    grind
  have hG : gradientSquare out=G+2*k*K+k*k*Q := by
    unfold gradientSquare
    rw [hvx,hvy]
    unfold G gradientSquare
    rw [hK]
    have hQ' : Q=edge.x.value*edge.x.value+edge.y.value*edge.y.value := by
      unfold Q edgeQ Jet.mul Jet.add Jet.parameter
      grind
    rw [hQ']
    grind
  have hdx : out.x.slope=(-gradientSquare out/2)*out.x.value := by
    rw [hG,hvx]
    have he := normal_x_algebra edge.x.value edge.y.value edge.z.value
      normal.x.value normal.y.value normal.z.value k hc hi
    dsimp only at he
    rw [← hK,← hQ] at he
    change -(k*k*Q/4)*normal.x.value+(-G/2)*normal.x.value+
      2*((-G-k*K-k*k*Q/4)*(k*normal.z.value/2))*(edge.y.value*normal.z.value)+
      2*(k*normal.z.value/2)*((-G/2)*(edge.y.value*normal.z.value)-edge.z.value*normal.y.value)-
      (normal.x.value+2*(k*normal.z.value/2)*(edge.y.value*normal.z.value))*(k*k*Q/4)=
        -(G+2*k*K+k*k*Q)/2*(normal.x.value+k*edge.y.value) at he
    rw [← he]
    unfold out emittedNormal
    simp only [Jet.div,Jet.mul,Jet.inv,Jet.add,Jet.neg,Jet.constant,Jet.parameter]
    simp only [hzv,hzd,hex,hey,hez,hax,hay,hcz]
    clear hinc hb hA hAd hTv hTd hZv hrK hchi hZd hzdef hK hQ hc hi hvx hvy hvz hG he
    grind
  have hdy : out.y.slope=(-gradientSquare out/2)*out.y.value := by
    rw [hG,hvy]
    have he := normal_y_algebra edge.x.value edge.y.value edge.z.value
      normal.x.value normal.y.value normal.z.value k hc hi
    dsimp only at he
    rw [← hK,← hQ] at he
    change -(k*k*Q/4)*normal.y.value+(-G/2)*normal.y.value+
      2*((-G-k*K-k*k*Q/4)*(k*normal.z.value/2))*(-edge.x.value*normal.z.value)+
      2*(k*normal.z.value/2)*(edge.z.value*normal.x.value+(G/2)*(edge.x.value*normal.z.value))-
      (normal.y.value+2*(k*normal.z.value/2)*(-edge.x.value*normal.z.value))*(k*k*Q/4)=
        -(G+2*k*K+k*k*Q)/2*(normal.y.value-k*edge.x.value) at he
    rw [← he]
    unfold out emittedNormal
    simp only [Jet.div,Jet.mul,Jet.inv,Jet.add,Jet.neg,Jet.constant,Jet.parameter]
    simp only [hzv,hzd,hex,hey,hez,hax,hay,hcz]
    clear hinc hb hA hAd hTv hTd hZv hrK hchi hZd hzdef hK hQ hc hi hvx hvy hvz hG he hdx
    grind
  have hdz : out.z.slope=(-gradientSquare out/2)*out.z.value := by
    rw [hG,hvz]
    unfold out emittedNormal
    simp only [Jet.div,Jet.mul,Jet.inv,Jet.add,Jet.neg,Jet.constant,Jet.parameter]
    rw [hzv,hzd,hZv,hZd]
    grind
  exact ⟨hvx,hvy,hvz,by rw [hvz]; exact hc,hdx,hdy,hdz⟩

end ConvexUnfolding.SectionC.StellarNormalJet
