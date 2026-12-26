module

public import ConvexUnfolding.Polyhedron.ExprSafety

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Literal stellar scalar expressions preserve the original operation ordering. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.LiteralStellarScalar
open Lean.Grind
open ConvexUnfolding.SectionB
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionB.StellarFirstJet
open ConvexUnfolding.SectionB.StellarBirthJet
open ConvexUnfolding.SectionC.StellarNormalJet

structure ESide where
  D : Expr
  X : Expr
  T : Expr
  z : Expr
  Z : Expr
  slope : Expr
  normal : E3
  deriving Repr

def edgeQ (e : E3) : Expr := e.x*e.x+e.y*e.y+Expr.param*e.z*e.z
def edgeK (e n : E3) : Expr := e.y*n.x-e.x*n.y

def scalar (beta R : Rat) (A : Expr) (n e : E3) : ESide :=
  let u := Expr.param
  let r := Expr.const R
  let b := Expr.const beta
  let q := edgeQ e
  let K := edgeK e n
  let D := b*A+r*u*K
  let X := u*r*r*q*n.z*n.z/(D*D)
  let T := n.z/(2*D)*(1-X/4)
  let mx := e.y*n.z-u*e.z*n.y
  let my := u*e.z*n.x-e.x*n.z
  let mz := e.x*n.y-e.y*n.x
  let z := q*u*r*r*T*T
  let Z := (1-z)*n.z+2*u*r*T*mz
  let nx := ((1-z)*n.x+2*r*T*mx)/(1+z)
  let ny := ((1-z)*n.y+2*r*T*my)/(1+z)
  let nz := Z/(1+z)
  ⟨D,X,T,z,Z,2*T*A/Z,⟨nx,ny,nz⟩⟩

theorem edgeQ_jet (e : E3) : totalJet (edgeQ e)=StellarBirthJet.edgeQ e.jet := by
  simp only [edgeQ,total_add,total_mul,total_param,StellarBirthJet.edgeQ,E3.jet,jet_mul_assoc]

theorem edgeK_jet (e n : E3) : totalJet (edgeK e n)=StellarBirthJet.edgeK e.jet n.jet := rfl

theorem edgeQ_safe (e : E3) (he : e.Safe) : Safe (edgeQ e) :=
  safe_add _ _ (safe_add _ _ (safe_mul _ _ he.1 he.1) (safe_mul _ _ he.2.1 he.2.1))
    (safe_mul _ _ (safe_mul _ _ safe_param he.2.2) he.2.2)

theorem edgeK_safe (e n : E3) (he : e.Safe) (hn : n.Safe) : Safe (edgeK e n) :=
  safe_sub _ _ (safe_mul _ _ he.2.1 hn.1) (safe_mul _ _ he.1 hn.2.1)

/-- Exact dual-number interpretation of all six literal scalar expressions. -/
theorem scalar_jets (beta R : Rat) (A : Expr) (n e : E3) :
    let out := scalar beta R A n e
    let s := side beta R (totalJet A) (totalJet n.z)
      (StellarBirthJet.edgeK e.jet n.jet) (StellarBirthJet.edgeQ e.jet)
    totalJet out.D=s.D ∧ totalJet out.X=s.X ∧ totalJet out.T=s.T ∧
    totalJet out.z=s.z ∧ totalJet out.Z=s.Z ∧ totalJet out.slope=s.slope ∧
      out.normal.jet=emittedNormal e.jet n.jet R s := by
  let out := scalar beta R A n e
  let s := side beta R (totalJet A) (totalJet n.z)
    (StellarBirthJet.edgeK e.jet n.jet) (StellarBirthJet.edgeQ e.jet)
  have hD : totalJet out.D=s.D := by
    simp only [out,s,scalar,side,total_add,total_mul,total_sub,total_div,total_const,total_param,
      total_one,total_two,total_four,E3.jet,edgeQ,edgeK,
      StellarBirthJet.edgeQ,StellarBirthJet.edgeK,Jet.div,jet_mul_assoc,jet_constant_factor]
  have hX : totalJet out.X=s.X := by
    simp only [out,s,scalar,side,total_add,total_mul,total_sub,total_div,total_const,total_param,
      total_one,total_two,total_four,E3.jet,edgeQ,edgeK,
      StellarBirthJet.edgeQ,StellarBirthJet.edgeK,Jet.div,jet_mul_assoc,jet_constant_factor]
  have hT : totalJet out.T=s.T := by
    simp only [out,s,scalar,side,total_add,total_mul,total_sub,total_div,total_const,total_param,
      total_one,total_two,total_four,E3.jet,edgeQ,edgeK,
      StellarBirthJet.edgeQ,StellarBirthJet.edgeK,Jet.div,jet_mul_assoc,jet_constant_factor]
  have hz : totalJet out.z=s.z := by
    simp only [out,s,scalar,side,total_add,total_mul,total_sub,total_div,total_const,total_param,
      total_one,total_two,total_four,E3.jet,edgeQ,edgeK,
      StellarBirthJet.edgeQ,StellarBirthJet.edgeK,Jet.div,jet_mul_assoc,jet_constant_factor]
  have hmz : totalJet (e.x*n.y-e.y*n.x)=(StellarBirthJet.edgeK e.jet n.jet).neg := by
    change ((totalJet e.x).mul (totalJet n.y)).add ((totalJet e.y).mul (totalJet n.x)).neg=_
    rw [← jet_neg_sub]
    rfl
  have hZ : totalJet out.Z=s.Z := by
    change (((Jet.constant 1).add (totalJet out.z).neg).mul (totalJet n.z)).add
      (((((Jet.constant 2).mul Jet.parameter).mul (Jet.constant R)).mul (totalJet out.T)).mul
        (totalJet (e.x*n.y-e.y*n.x)))=s.Z
    rw [hz,hT,hmz,jet_mul_neg]
    rfl
  have hs : totalJet out.slope=s.slope := by
    change totalJet (2*out.T*A/out.Z)=_
    rw [total_div,total_mul,total_mul,total_two,hT,hZ]
    rfl
  have hn : out.normal.jet=emittedNormal e.jet n.jet R s := by
    have hform : out.normal=⟨((1-out.z)*n.x+2*Expr.const R*out.T*(e.y*n.z-Expr.param*e.z*n.y))/(1+out.z),
      ((1-out.z)*n.y+2*Expr.const R*out.T*(Expr.param*e.z*n.x-e.x*n.z))/(1+out.z),
      out.Z/(1+out.z)⟩ := rfl
    rw [hform]
    simp only [E3.jet,total_div,total_add,total_mul,total_sub,total_one,total_two,
      total_const,total_param,hT,hz,hZ,emittedNormal]
  exact ⟨hD,hX,hT,hz,hZ,hs,hn⟩

/-- Domain safety of the actual side arithmetic. Every inverse is justified
by the reference-value identities, including D², 2D, Z and 1+z. -/
theorem scalar_safe (beta R : Rat) (A : Expr) (n e : E3)
    (hAs : Safe A) (hn : n.Safe) (he : e.Safe)
    (hb : beta≠0) (hA : (totalJet A).value≠0)
    (hc : (totalJet n.z).value*(totalJet n.z).value=1)
    (hAd : (totalJet A).slope=(gradientSquare n.jet/2)*(totalJet A).value)
    (hcd : (totalJet n.z).slope=(-gradientSquare n.jet/2)*(totalJet n.z).value) :
    let out := scalar beta R A n e
    Safe out.D ∧ Safe out.X ∧ Safe out.T ∧ Safe out.z ∧ Safe out.Z ∧
      Safe out.slope ∧ out.normal.Safe := by
  let out := scalar beta R A n e
  have h0 := safe_const (0:Rat)
  have h1 := safe_const (1:Rat)
  have h2 := safe_const (2:Rat)
  have h4 := safe_const (4:Rat)
  have hr := safe_const R
  have hbeta := safe_const beta
  have hq := edgeQ_safe e he
  have hk := edgeK_safe e n he hn
  have hD : Safe out.D := safe_add _ _ (safe_mul _ _ hbeta hAs)
    (safe_mul _ _ (safe_mul _ _ hr safe_param) hk)
  have hDv : (totalJet out.D).value=beta*(totalJet A).value := by
    change beta*(totalJet A).value+R*0*(totalJet (edgeK e n)).value=beta*(totalJet A).value
    grind
  have hD0 : (totalJet out.D).value≠0 := by rw [hDv]; grind
  have hDD0 : (totalJet (out.D*out.D)).value≠0 := by
    change (totalJet out.D).value*(totalJet out.D).value≠0
    grind
  have hX : Safe out.X := safe_div _ _
    (safe_mul _ _ (safe_mul _ _ (safe_mul _ _ (safe_mul _ _ (safe_mul _ _ safe_param hr) hr) hq) hn.2.2) hn.2.2)
    (safe_mul _ _ hD hD) hDD0
  have h2D0 : (totalJet ((2:Expr)*out.D)).value≠0 := by
    change 2*(totalJet out.D).value≠0
    grind
  have h4v : (totalJet (4:Expr)).value≠0 := by change (4:Rat)≠0; decide
  have hT : Safe out.T := safe_mul _ _ (safe_div _ _ hn.2.2 (safe_mul _ _ h2 hD) h2D0)
    (safe_sub _ _ h1 (safe_div _ _ hX h4 h4v))
  have hz : Safe out.z :=
    safe_mul _ _ (safe_mul _ _ (safe_mul _ _ (safe_mul _ _ (safe_mul _ _ hq safe_param) hr) hr) hT) hT
  have hmx : Safe (e.y*n.z-Expr.param*e.z*n.y) :=
    safe_sub _ _ (safe_mul _ _ he.2.1 hn.2.2) (safe_mul _ _ (safe_mul _ _ safe_param he.2.2) hn.2.1)
  have hmy : Safe (Expr.param*e.z*n.x-e.x*n.z) :=
    safe_sub _ _ (safe_mul _ _ (safe_mul _ _ safe_param he.2.2) hn.1) (safe_mul _ _ he.1 hn.2.2)
  have hmz : Safe (e.x*n.y-e.y*n.x) :=
    safe_sub _ _ (safe_mul _ _ he.1 hn.2.1) (safe_mul _ _ he.2.1 hn.1)
  have hZ : Safe out.Z := safe_add _ _ (safe_mul _ _ (safe_sub _ _ h1 hz) hn.2.2)
    (safe_mul _ _ (safe_mul _ _ (safe_mul _ _ (safe_mul _ _ h2 safe_param) hr) hT) hmz)
  have hjets := scalar_jets beta R A n e
  dsimp only at hjets
  have hSz := scalar_first_jets beta R (gradientSquare n.jet) (totalJet A) (totalJet n.z)
    (StellarBirthJet.edgeK e.jet n.jet) (StellarBirthJet.edgeQ e.jet) hb hA hc hAd hcd
  dsimp only at hSz
  have hZv : (totalJet out.Z).value=(totalJet n.z).value := by
    change (totalJet (scalar beta R A n e).Z).value=_
    rw [hjets.2.2.2.2.1]
    exact hSz.2.2.1
  have hc0 : (totalJet n.z).value≠0 := by grind
  have hZ0 : (totalJet out.Z).value≠0 := by rw [hZv]; exact hc0
  have hsl : Safe out.slope := safe_div _ _ (safe_mul _ _ (safe_mul _ _ h2 hT) hAs) hZ hZ0
  have hzv : (totalJet out.z).value=0 := by
    change (totalJet (edgeQ e*Expr.param*Expr.const R*Expr.const R*out.T*out.T)).value=0
    simp only [total_mul,total_param,total_const,Jet.mul,Jet.parameter,Jet.constant]
    grind
  have hden : Safe ((1:Expr)+out.z) := safe_add _ _ h1 hz
  have hden0 : (totalJet ((1:Expr)+out.z)).value≠0 := by
    change 1+(totalJet out.z).value≠0
    rw [hzv]
    grind
  have htwoRT := safe_mul _ _ (safe_mul _ _ h2 hr) hT
  have hnx := safe_div _ _ (safe_add _ _ (safe_mul _ _ (safe_sub _ _ h1 hz) hn.1)
    (safe_mul _ _ htwoRT hmx)) hden hden0
  have hny := safe_div _ _ (safe_add _ _ (safe_mul _ _ (safe_sub _ _ h1 hz) hn.2.1)
    (safe_mul _ _ htwoRT hmy)) hden hden0
  exact ⟨hD,hX,hT,hz,hZ,hsl,hnx,hny,safe_div _ _ hZ hden hden0⟩

end ConvexUnfolding.SectionC.LiteralStellarScalar
