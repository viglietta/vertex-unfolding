module

public import ConvexUnfolding.Polyhedron.Source.SourcePlaneLiteral

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Structural zero-reference safety and exact first jets of the unchanged literal
independent source-plane construction. No source-count or recursively inherited
point bound appears in these local identities. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourcePlaneJets
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionB.StellarBirthJet
open DividedDifference ExprSafety PointwiseEvaluation SourcePlaneLiteral

/-- Total reference evaluation agrees with the value component of the exact
jet, even before division safety is established. -/
theorem total_jet_reference (e : Expr) : (totalJet e).value=value 0 e := by
  induction e with
  | const q => rfl
  | param => rfl
  | neg e ih => change -(totalJet e).value= -value 0 e; rw [ih]
  | add e f ihe ihf => change (totalJet e).value+(totalJet f).value=value 0 e+value 0 f; rw [ihe,ihf]
  | mul e f ihe ihf => change (totalJet e).value*(totalJet f).value=value 0 e*value 0 f; rw [ihe,ihf]
  | inv e ih => change 1/(totalJet e).value=1/value 0 e; rw [ih]

theorem safe_iff_defined_zero (e : Expr) : Safe e ↔ DefinedAt 0 e := by
  induction e with
  | const q => rfl
  | param => rfl
  | neg e ih => exact ih
  | add e f ihe ihf => exact and_congr ihe ihf
  | mul e f ihe ihf => exact and_congr ihe ihf
  | inv e ih => simp only [Safe,DefinedAt,ih,total_jet_reference]

def factor (q : Rat) : Expr := 1-Expr.param*Expr.const q/4
def circle (q : Rat) : Expr := Expr.param*Expr.const q*factor q*factor q/4

theorem factor_jet (q : Rat) : totalJet (factor q)=⟨1,-q/4⟩ := by
  apply CircuitProgram.jet_ext <;>
    simp only [factor,total_sub,total_mul,total_div,total_const,total_param,total_one,total_four,
      Jet.add,Jet.neg,Jet.mul,Jet.div,Jet.inv,Jet.constant,Jet.parameter] <;> grind

theorem circle_jet (q : Rat) : totalJet (circle q)=⟨0,q/4⟩ := by
  apply CircuitProgram.jet_ext <;>
    simp only [circle,total_mul,total_div,total_const,total_param,total_four,factor_jet,
      Jet.mul,Jet.div,Jet.inv,Jet.constant,Jet.parameter] <;> grind

theorem factor_safe (q : Rat) : Safe (factor q) :=
  safe_sub _ _ (safe_const 1)
    (safe_div _ _ (safe_mul _ _ safe_param (safe_const q)) (safe_const 4) (by decide +kernel))

theorem circle_safe (q : Rat) : Safe (circle q) :=
  safe_div _ _ (safe_mul _ _ (safe_mul _ _ (safe_mul _ _ safe_param (safe_const q))
    (factor_safe q)) (factor_safe q)) (safe_const 4) (by decide +kernel)

def normalJet (gx gy : Rat) : J3 :=
  let k := -(gx*gx+gy*gy)/2
  ⟨⟨gx,k*gx⟩,⟨gy,k*gy⟩,⟨1,k⟩⟩

theorem j3_ext {a b : J3} (hx : a.x=b.x) (hy : a.y=b.y) (hz : a.z=b.z) : a=b := by
  cases a
  cases b
  cases hx
  cases hy
  cases hz
  rfl

theorem normal_jet (gx gy : Rat) : (normal gx gy).jet=normalJet gx gy := by
  let q := gx*gx+gy*gy
  change (⟨totalJet (Expr.const gx*factor q/(1+circle q)),
    totalJet (Expr.const gy*factor q/(1+circle q)),
    totalJet ((1-circle q)/(1+circle q))⟩:J3)=normalJet gx gy
  apply j3_ext <;> apply CircuitProgram.jet_ext <;>
    simp only [total_div,total_mul,total_add,total_sub,total_const,total_one,factor_jet,circle_jet,
      normalJet,Jet.div,Jet.inv,Jet.mul,Jet.add,Jet.neg,Jet.constant,q] <;> grind

theorem normal_safe (gx gy : Rat) : (normal gx gy).Safe := by
  let q := gx*gx+gy*gy
  have hf := factor_safe q
  have hz := circle_safe q
  have hd := safe_add (1:Expr) (circle q) (safe_const 1) hz
  have hn : (totalJet ((1:Expr)+circle q)).value≠0 := by
    simp only [total_add,total_one,circle_jet,Jet.add,Jet.constant]
    decide +kernel
  exact ⟨safe_div _ _ (safe_mul _ _ (safe_const gx) hf) hd hn,
    safe_div _ _ (safe_mul _ _ (safe_const gy) hf) hd hn,
    safe_div _ _ (safe_sub _ _ (safe_const 1) hz) hd hn⟩

theorem normal_form (gx gy : Rat) : StellarNormalJet.NormalForm (normal gx gy).jet := by
  rewrite [normal_jet]
  unfold StellarNormalJet.NormalForm normalJet gradientSquare
  grind

/-- Every coordinate of a plane row has the same first-jet factor. -/
def RowFactor (a : J3) (k : Rat) : Prop :=
  a.x.slope=k*a.x.value ∧ a.y.slope=k*a.y.value ∧ a.z.slope=k*a.z.value

theorem normal_row_factor (gx gy : Rat) :
    RowFactor (normal gx gy).jet (-(gx*gx+gy*gy)/2) := by
  rewrite [normal_jet]
  unfold RowFactor normalJet
  grind

theorem planeDet_safe (a b : E3) (ha : a.Safe) (hb : b.Safe) : Safe (planeDet a b) :=
  safe_sub _ _ (safe_mul _ _ ha.2.1 hb.2.2) (safe_mul _ _ ha.2.2 hb.2.1)

theorem intersection_safe (a b : E3) (ha : a.Safe) (hb : b.Safe)
    (hd : (totalJet (planeDet a b)).value≠0) : (intersection a b).Safe := by
  have hr := safe_div (-a.x) (2:Expr) (safe_neg a.x ha.1) (safe_const 2) (by decide +kernel)
  have ht := safe_div (-b.x) (2:Expr) (safe_neg b.x hb.1) (safe_const 2) (by decide +kernel)
  have hD := planeDet_safe a b ha hb
  exact ⟨safe_add _ _ (safe_const (1/2)) (safe_mul _ _ (safe_const 0) safe_param),
    safe_div _ _ (safe_sub _ _ (safe_mul _ _ hr hb.2.2) (safe_mul _ _ ha.2.2 ht)) hD hd,
    safe_div _ _ (safe_sub _ _ (safe_mul _ _ ha.2.1 ht) (safe_mul _ _ hr hb.2.1)) hD hd⟩

/-- Multiplicative first-jet factors of the two plane rows cancel in the
literal two-plane solve. This is a structural proof of stationarity of the
actual coordinate expressions, not a supplied derivative certificate. -/
theorem intersection_stationary (a b : E3) (k l : Rat)
    (ha : RowFactor a.jet k) (hb : RowFactor b.jet l)
    (hd : (totalJet (planeDet a b)).value≠0) : Stationary (intersection a b).jet := by
  rcases ha with ⟨hax,hay,haz⟩
  rcases hb with ⟨hbx,hby,hbz⟩
  dsimp only [E3.jet] at hax hay haz hbx hby hbz
  have hD : (totalJet (planeDet a b)).slope=(k+l)*(totalJet (planeDet a b)).value := by
    simp only [planeDet,total_sub,total_mul,Jet.add,Jet.neg,Jet.mul]
    grind
  have hY : (totalJet ((-a.x/2)*b.z-a.z*(-b.x/2))).slope=
      (k+l)*(totalJet ((-a.x/2)*b.z-a.z*(-b.x/2))).value := by
    simp only [total_sub,total_mul,total_div,total_neg,total_two,
      Jet.add,Jet.neg,Jet.mul,Jet.div,Jet.inv,Jet.constant]
    grind
  have hZ : (totalJet (a.y*(-b.x/2)-(-a.x/2)*b.y)).slope=
      (k+l)*(totalJet (a.y*(-b.x/2)-(-a.x/2)*b.y)).value := by
    simp only [total_sub,total_mul,total_div,total_neg,total_two,
      Jet.add,Jet.neg,Jet.mul,Jet.div,Jet.inv,Jet.constant]
    grind
  refine ⟨?_,?_,?_⟩
  · change (totalJet (Expr.const (1/2)+0*Expr.param)).slope=0
    simp only [total_add,total_mul,total_const,total_zero,total_param,
      Jet.add,Jet.mul,Jet.constant,Jet.parameter]
    grind
  · exact ratio_zero_jet (totalJet ((-a.x/2)*b.z-a.z*(-b.x/2)))
      (totalJet (planeDet a b)) (k+l) hd hY hD
  · exact ratio_zero_jet (totalJet (a.y*(-b.x/2)-(-a.x/2)*b.y))
      (totalJet (planeDet a b)) (k+l) hd hZ hD

theorem planeDet_reference (gx gy hx hy : Rat) :
    (totalJet (planeDet (normal gx gy) (normal hx hy))).value=gy-hy := by
  rewrite [total_jet_reference,planeDet_value,normal_value,normal_value,
    normal_reference,normal_reference]
  grind

theorem sourcePoint_safe (gx gy hx hy : Rat) (hd : gy≠hy) :
    (sourcePoint gx gy hx hy).Safe := by
  apply intersection_safe _ _ (normal_safe gx gy) (normal_safe hx hy)
  rewrite [planeDet_reference]
  grind

theorem sourcePoint_stationary (gx gy hx hy : Rat) (hd : gy≠hy) :
    Stationary (sourcePoint gx gy hx hy).jet := by
  apply intersection_stationary _ _ (-(gx*gx+gy*gy)/2) (-(hx*hx+hy*hy)/2)
    (normal_row_factor gx gy) (normal_row_factor hx hy)
  rewrite [planeDet_reference]
  grind

def referencePoint (gx gy hx hy : Rat) : Q3 :=
  ⟨1/2,(hx-gx)/(2*(gy-hy)),(gx*hy-gy*hx)/(2*(gy-hy))⟩

/-- Exact rational reference coordinates of the two adjacent independently
chosen source planes. The denominator is exactly the adjacent slope difference. -/
theorem sourcePoint_reference (gx gy hx hy : Rat) (hd : gy≠hy) :
    (sourcePoint gx gy hx hy).value 0=referencePoint gx gy hx hy := by
  rewrite [sourcePoint_value,normal_reference,normal_reference]
  apply q3_ext <;> unfold intersectionValue referencePoint <;> grind

def constantPoint (p : Q3) : J3 := ⟨Jet.constant p.x,Jet.constant p.y,Jet.constant p.z⟩

/-- Both the exact zero coefficient and all three zero first coefficients of
the actual source point are proved, uniformly in the number of source points. -/
theorem sourcePoint_jet (gx gy hx hy : Rat) (hd : gy≠hy) :
    (sourcePoint gx gy hx hy).jet=constantPoint (referencePoint gx gy hx hy) := by
  have hs := sourcePoint_stationary gx gy hx hy hd
  have hv := sourcePoint_reference gx gy hx hy hd
  have hx := congrArg Q3.x hv
  have hy' := congrArg Q3.y hv
  have hz := congrArg Q3.z hv
  apply j3_ext <;> apply CircuitProgram.jet_ext
  · exact (total_jet_reference _).trans hx
  · exact hs.1
  · exact (total_jet_reference _).trans hy'
  · exact hs.2.1
  · exact (total_jet_reference _).trans hz
  · exact hs.2.2

end ConvexUnfolding.SectionC.SourcePlaneJets
