module

public import ConvexUnfolding.Nets.FixedSupport.ReliefBox
public import ConvexUnfolding.Nets.FixedSupport.ReferenceHistory

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Lemma 1 (height decomposition) for the inherited Lean fixed geometry

A height form `⟨h0, g, b0, b1, b2, d, dm⟩` stands for the height
`h0 + t3 g + t0 b0 + t1 b1 + t2 b2 + (t3/2^768) ε d`; the last field `dm`
carries the value of `d` at `ξ = 1` (a computable upper bound for `d`).
`formRun ξ` replays the 887 fixed births symbolically over the macro reference
data, with the unit height increments of `ReliefBox`.

`height_decomposition` (Lemma 1 of the addendum, in Lean): for the actual
macro execution and EVERY box relief `boxRelief (1/T) t0 t1 t2 ε ξ` with
`0 ≤ ξ ≤ 1`, the inherited history output `out` has reference corners equal
to the evaluated forms of `formRun ξ`; the forms of `formRun ξ` agree with the
relief-free forms of `formRun 1` except in the `d` field, and every corner
satisfies `0 ≤ d ≤ dm`. Thus every reference height is
`h0 + t3 g + Σ t_i b_i + ρ ε D` with `ρ = 2^-768 t3`, footprints, `h0`, `g`,
`b_i` independent of the box point, and `0 ≤ D ≤ dm` with `dm` relief-free.

-/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.DyadicBounds

/-- A symbolic reference height. -/
structure HForm where
  h0 : Rat
  g : Rat
  b0 : Rat
  b1 : Rat
  b2 : Rat
  d : Rat
  dm : Rat
  deriving Repr, DecidableEq

/-- Componentwise `Σ c_i z_i + r`. -/
def formAp (c0 c1 c2 : Rat) (z0 z1 z2 r : HForm) : HForm :=
  ⟨c0*z0.h0+c1*z1.h0+c2*z2.h0+r.h0, c0*z0.g+c1*z1.g+c2*z2.g+r.g,
   c0*z0.b0+c1*z1.b0+c2*z2.b0+r.b0, c0*z0.b1+c1*z1.b1+c2*z2.b1+r.b1,
   c0*z0.b2+c1*z1.b2+c2*z2.b2+r.b2, c0*z0.d+c1*z1.d+c2*z2.d+r.d,
   c0*z0.dm+c1*z1.dm+c2*z2.dm+r.dm⟩

/-- The unit increment of birth `k`. -/
def unitForm (xi : Rat) (k : Nat) : HForm :=
  ⟨0,guardUnit k,baseUnit 0 k,baseUnit 1 k,baseUnit 2 k,pertUnit xi k,pertUnit 1 k⟩

def constForm (h : Rat) : HForm := ⟨h,0,0,0,0,0,0⟩

def macroForm : List (RFacet HForm) := macroRef.map (RFacet.map constForm)

/-- The symbolic replay of the 887 fixed births. -/
def formRun (xi : Rat) : Option (List (RFacet HForm)) :=
  rhist formAp macroForm (planItems (unitForm xi))

/-- The height a form denotes at the box point `(t3, t0, t1, t2, ε)`. -/
def HForm.eval (t3 t0 t1 t2 eps : Rat) (z : HForm) : Rat :=
  z.h0+t3*z.g+t0*z.b0+t1*z.b1+t2*z.b2+(t3/power 768)*eps*z.d

/-- Replace the profile at `ξ` by its value at `ξ = 1`. -/
def HForm.bound (z : HForm) : HForm := ⟨z.h0,z.g,z.b0,z.b1,z.b2,z.dm,z.dm⟩

theorem eval_formAp (t3 t0 t1 t2 eps : Rat) (c0 c1 c2 : Rat) (z0 z1 z2 r : HForm) :
    (formAp c0 c1 c2 z0 z1 z2 r).eval t3 t0 t1 t2 eps=
      ratAp c0 c1 c2 (z0.eval t3 t0 t1 t2 eps) (z1.eval t3 t0 t1 t2 eps)
        (z2.eval t3 t0 t1 t2 eps) (r.eval t3 t0 t1 t2 eps) := by
  unfold formAp HForm.eval ratAp
  generalize t3/power 768 = q
  grind

theorem bound_formAp (c0 c1 c2 : Rat) (z0 z1 z2 r : HForm) :
    (formAp c0 c1 c2 z0 z1 z2 r).bound=formAp c0 c1 c2 z0.bound z1.bound z2.bound r.bound := rfl

theorem bound_unitForm (xi : Rat) (k : Nat) : (unitForm xi k).bound=unitForm 1 k := rfl

theorem eval_unitForm (t3 t0 t1 t2 eps xi : Rat) (k : Nat) :
    (unitForm xi k).eval t3 t0 t1 t2 eps=boxRelief t3 t0 t1 t2 eps xi k := by
  rw [boxRelief_decomp]
  unfold unitForm HForm.eval
  grind

theorem macroForm_eval (t3 t0 t1 t2 eps : Rat) :
    macroForm.map (RFacet.map (HForm.eval t3 t0 t1 t2 eps))=macroRef := by
  unfold macroForm
  rw [List.map_map]
  conv => rhs; rw [← List.map_id macroRef]
  apply List.map_congr_left
  intro f _
  cases f with
  | mk p0 p1 p2 =>
    simp only [Function.comp_def,RFacet.map,RPt.map,HForm.eval,constForm,id]
    congr 1 <;> (congr 1; grind)

theorem macroForm_bound : macroForm.map (RFacet.map HForm.bound)=macroForm := by
  unfold macroForm
  rw [List.map_map]
  rfl

/-- Corner invariant `0 ≤ d ≤ dm`. -/
def DBound (z : HForm) : Prop := 0≤z.d ∧ z.d≤z.dm

theorem dbound_formAp (c0 c1 c2 : Rat) (z0 z1 z2 r : HForm)
    (h0 : 0<c0) (h1 : 0<c1) (h2 : 0<c2)
    (q0 : DBound z0) (q1 : DBound z1) (q2 : DBound z2) (qr : DBound r) :
    DBound (formAp c0 c1 c2 z0 z1 z2 r) := by
  unfold DBound formAp at *
  have a0 := Rat.mul_nonneg (Rat.le_of_lt h0) q0.1
  have a1 := Rat.mul_nonneg (Rat.le_of_lt h1) q1.1
  have a2 := Rat.mul_nonneg (Rat.le_of_lt h2) q2.1
  have m0 := Rat.mul_le_mul_of_nonneg_left q0.2 (Rat.le_of_lt h0)
  have m1 := Rat.mul_le_mul_of_nonneg_left q1.2 (Rat.le_of_lt h1)
  have m2 := Rat.mul_le_mul_of_nonneg_left q2.2 (Rat.le_of_lt h2)
  dsimp only
  constructor <;> grind

/-- Lemma 1 of the addendum for the inherited Lean fixed geometry. -/
theorem height_decomposition (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (t3 t0 t1 t2 eps xi : Rat) (hxi0 : 0≤xi) (hxi1 : xi≤1) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env)
      (fixedActions (boxRelief t3 t0 t1 t2 eps xi))=some out) :
    ∃ outx out1 : List (RFacet HForm), formRun xi=some outx ∧ formRun 1=some out1 ∧
      out.map refFacet=outx.map (RFacet.map (HForm.eval t3 t0 t1 t2 eps)) ∧
      outx.map (RFacet.map HForm.bound)=out1 ∧
      ∀ f, f∈outx → f.All DBound := by
  have hr := fixed_reference env hrun _ out hh
  -- the symbolic replay succeeds because the Rat replay does
  have hs : (formRun xi).isSome=true := by
    unfold formRun
    rw [rhist_isSome]
    have hr' := rhist_isSome ratAp macroRef (planItems (boxRelief t3 t0 t1 t2 eps xi))
    rw [hr] at hr'
    have hl : macroForm.length=macroRef.length := by unfold macroForm; simp
    rw [hl]
    unfold planItems
    rw [planItemsFrom_idx (unitForm xi) (boxRelief t3 t0 t1 t2 eps xi)]
    exact hr'.symm
  obtain ⟨outx,hx⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨outx,outx.map (RFacet.map HForm.bound),hx,?_,?_,rfl,?_⟩
  · have hb := rhist_map formAp formAp HForm.bound (fun _ _ _ _ _ _ _ => bound_formAp _ _ _ _ _ _ _)
      _ _ _ hx
    unfold formRun at hb ⊢
    rw [macroForm_bound] at hb
    unfold planItems at hb ⊢
    rw [planItemsFrom_map] at hb
    exact hb
  · have he := rhist_map formAp ratAp (HForm.eval t3 t0 t1 t2 eps)
      (fun _ _ _ _ _ _ _ => eval_formAp _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ hx
    rw [macroForm_eval] at he
    unfold planItems at he hr
    rw [planItemsFrom_map] at he
    have hfun : (fun j => (unitForm xi j).eval t3 t0 t1 t2 eps)=boxRelief t3 t0 t1 t2 eps xi :=
      funext fun j => eval_unitForm t3 t0 t1 t2 eps xi j
    rw [hfun,hr] at he
    exact Option.some.inj he
  · apply rhist_forall formAp DBound (fun _ _ _ _ _ _ _ h0 h1 h2 q0 q1 q2 qr =>
      dbound_formAp _ _ _ _ _ _ _ h0 h1 h2 q0 q1 q2 qr) macroForm (planItems (unitForm xi)) outx
    · intro f hf
      unfold macroForm at hf
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
      refine ⟨?_,?_,?_⟩ <;> exact ⟨Rat.le_refl,Rat.le_refl⟩
    · intro it hit
      obtain ⟨p0,p1,p2,j,hj⟩ := planItemsFrom_positive (unitForm xi) 0 plan it hit
      refine ⟨p0,p1,p2,?_⟩
      rw [hj]
      exact pertUnit_bounds xi hxi0 hxi1 j
    · exact hx

end ConvexUnfolding.SectionH.FixedSupport
