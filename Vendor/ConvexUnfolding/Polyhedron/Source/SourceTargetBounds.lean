module

public import ConvexUnfolding.Polyhedron.Source.SourceTargets

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Bounds for the actual backward source targets and actual birth factors. These
prove every premise of the finite-precision square-root estimate from scalar
source data, rather than accepting numerical bound certificates. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceTargetBounds
open Lean.Grind
open SourceTargets SourceHeightCompiler SourceReferenceCurvature
  SourceReferenceGradients SourceRounding SourcePlacement
  CircuitBounds DyadicBounds

def totalWeight : List Weighted → Nat
  | [] => 0
  | r::rs => r.weight+totalWeight rs

def sumMass (nu : Rat) (T : Nat) : List Target → Rat
  | [] => 0
  | r::rs => mass nu T r.item+sumMass nu T rs

theorem mass_nonnegative (nu : Rat) (T : Nat) (r : Weighted)
    (hn : 0≤nu) (hT : 0<T) : 0≤mass nu T r := by
  have ht : 0<(T:Rat) := Rat.natCast_pos.mpr hT
  have hw : 0≤(r.weight:Rat) := Rat.natCast_nonneg
  have hi := Rat.le_of_lt (inverse_positive (T:Rat) ht)
  have hp := Rat.mul_nonneg hn (Rat.mul_nonneg hw hi)
  unfold mass
  grind

theorem sumMass_nonnegative (nu : Rat) (T : Nat) (rs : List Target)
    (hn : 0≤nu) (hT : 0<T) : 0≤sumMass nu T rs := by
  induction rs with
  | nil => exact Rat.le_refl
  | cons r rs ih =>
    have hm := mass_nonnegative nu T r.item hn hT
    change 0≤mass nu T r.item+sumMass nu T rs
    grind

theorem sumMass_targets (nu : Rat) (T : Nat) (rs : List Weighted) :
    sumMass nu T (targets nu T rs)=nu*((totalWeight rs:Rat)/(T:Rat)) := by
  induction rs with
  | nil => change (0:Rat)=nu*((0:Rat)/(T:Rat)); grind
  | cons r rs ih =>
    change mass nu T r+sumMass nu T (targets nu T rs)=nu*(((r.weight+totalWeight rs:Nat):Rat)/(T:Rat))
    rewrite [ih]
    simp only [mass,Rat.natCast_add]
    grind

/-- Actual wanted values are bounded by all requested masses, and every one
is at least its own requested mass because the inherited weight is positive. -/
theorem wanted_bounds (nu : Rat) (T : Nat) (y : Rat) (rs : List Target)
    (hn : 0≤nu) (hT : 0<T) (hc : Consistent nu T rs) (ho : Ordered y rs) :
    ∀r, r∈rs → 0≤r.wanted ∧ mass nu T r.item≤r.wanted ∧ r.wanted≤sumMass nu T rs := by
  induction rs generalizing y with
  | nil => intro r hr; cases hr
  | cons r rs ih =>
    have htail := ih r.item.y hc.2 ho.2
    have hm := mass_nonnegative nu T r.item hn hT
    have hr : 0≤r.wanted ∧ mass nu T r.item≤r.wanted ∧ r.wanted≤sumMass nu T (r::rs) := by
      cases rs with
      | nil =>
        have hrec := hc.1
        change r.wanted=mass nu T r.item+0 at hrec
        change 0≤r.wanted ∧ mass nu T r.item≤r.wanted ∧ r.wanted≤mass nu T r.item+0
        grind
      | cons next rest =>
        have hnext := htail next (by simp)
        have hy := ordered_positive r.item.y (next::rest) ho.2
        have hny := ordered_positive next.item.y rest ho.2.2
        have hprod := Rat.mul_nonneg (Rat.le_of_lt hny) (Rat.le_of_lt (inverse_positive r.item.y hy))
        have hb0 : 0≤next.item.y/r.item.y := by grind
        have hb1 : next.item.y/r.item.y≤1 := by
          have hb := (Rat.div_lt_iff hy).mpr (show next.item.y<1*r.item.y by have h := ho.2.1; grind)
          exact Rat.le_of_lt hb
        have hterm := Rat.mul_nonneg hb0 hnext.1
        have hupper := Rat.mul_nonneg (show 0≤1-next.item.y/r.item.y by grind) hnext.1
        have hrec := hc.1
        change r.wanted=mass nu T r.item+(next.item.y/r.item.y)*next.wanted at hrec
        change 0≤r.wanted ∧ mass nu T r.item≤r.wanted ∧
          r.wanted≤mass nu T r.item+sumMass nu T (next::rest)
        grind
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hr
    · have h := htail t ht
      refine ⟨h.1,h.2.1,?_⟩
      change t.wanted≤mass nu T r.item+sumMass nu T rs
      grind

theorem target_wanted_bounds (nu : Rat) (T : Nat) (y : Rat) (rs : List Weighted)
    (hn : 0≤nu) (hT : 0<T) (ho : WeightedOrder y rs) :
    ∀r, r∈targets nu T rs →
      0≤r.wanted ∧ mass nu T r.item≤r.wanted ∧
      r.wanted≤nu*((totalWeight rs:Rat)/(T:Rat)) := by
  have h := wanted_bounds nu T y (targets nu T rs) hn hT (targets_consistent nu T rs)
    (targets_ordered nu T rs y ho)
  rewrite [sumMass_targets] at h
  exact h

theorem factor_positive (previousY currentY : Rat) (hc : 0<currentY) (hy : currentY<previousY) :
    0<factor previousY currentY :=
  birthFactor_positive (previousY,0) (currentY,0) hc hy

theorem factor_upper (previousY currentY : Rat) (hc : 0<currentY) (hy : currentY<previousY) :
    factor previousY currentY≤2*previousY := by
  let q := currentY/previousY
  let w := (1-currentY/previousY)/2
  have hb := birth_positive previousY currentY 0 hc hy
  change 0<q ∧ 0<w ∧ 0<w ∧ q+w+w=1 at hb
  have hp : 0<previousY := by grind
  have hq1 : q≤1 := by grind
  have hw1 : w≤1 := by grind
  have hp1 := Rat.mul_nonneg (show 0≤1-q by grind) (Rat.le_of_lt hb.2.1)
  have hp2 := Rat.mul_nonneg (show 0≤1-q*w by grind) (Rat.le_of_lt hb.2.1)
  have hp3 := Rat.mul_nonneg (show 0≤2*previousY by grind) (show 0≤1-q*w*w by grind)
  change 2*previousY*q*w*w≤2*previousY
  grind

/-- The exact conditions needed by initial_curvature_error_lt, recorded as a
property of the actual target list and proved below from its input data. -/
def ValidBounds (previousY : Rat) : List Target → Prop
  | [] => True
  | r::rs => 0<factor previousY r.item.y ∧ 0≤r.wanted ∧
      factor previousY r.item.y*r.wanted≤1 ∧ ValidBounds r.item.y rs

theorem valid_bounds_of_wanted (y : Rat) (rs : List Target) (hy : y≤1)
    (ho : Ordered y rs) (hw : ∀r, r∈rs → 0≤r.wanted ∧ r.wanted≤1/2) :
    ValidBounds y rs := by
  induction rs generalizing y with
  | nil => trivial
  | cons r rs ih =>
    have hyr := ordered_positive r.item.y rs ho.2
    have hc := factor_positive y r.item.y hyr ho.1
    have hcu := factor_upper y r.item.y hyr ho.1
    have hcw : factor y r.item.y≤2 := by grind
    have hr := hw r (by simp)
    have hp := Rat.mul_nonneg (show 0≤2-factor y r.item.y by grind) hr.1
    have hq : factor y r.item.y*r.wanted≤1 := by grind
    refine ⟨hc,hr.1,hq,ih r.item.y (by have h := ho.1; grind) ho.2 ?_⟩
    exact fun t ht => hw t (List.mem_cons_of_mem _ ht)

theorem targets_valid_bounds (nu : Rat) (T : Nat) (y : Rat) (rs : List Weighted)
    (hn : 0≤nu) (hT : 0<T) (hy : y≤1) (ho : WeightedOrder y rs)
    (hm : nu*((totalWeight rs:Rat)/(T:Rat))≤1/2) :
    ValidBounds y (targets nu T rs) := by
  apply valid_bounds_of_wanted y _ hy (targets_ordered nu T rs y ho)
  intro r hr
  have h := target_wanted_bounds nu T y rs hn hT ho r hr
  exact ⟨h.1,by have hu := h.2.2; grind⟩

/-- The actual fixed curvature unit in the reference program. -/
def sourceNu : Rat := 1/(2:Rat)^600

theorem sourceNu_bounds : 0<sourceNu ∧ 3*sourceNu≤1/2 := by decide +kernel
theorem rootY_upper : rootY≤1 := by decide +kernel

theorem source_mass_bound (T : Nat) (rs : List Weighted) (hT : 0<T)
    (hs : totalWeight rs=3*T) : sourceNu*((totalWeight rs:Rat)/(T:Rat))≤1/2 := by
  have ht : (T:Rat)≠0 := by have h := Rat.natCast_pos.mpr hT; grind
  rewrite [hs]
  simp only [Rat.natCast_mul,Rat.natCast_ofNat]
  have hratio : (3*(T:Rat))/(T:Rat)=3 := by grind
  rewrite [hratio]
  have hb := sourceNu_bounds.2
  grind

/-- For the actual positive integer source normalization sum(weights)=3T,
all factor/square-root-input bounds are conclusions. -/
theorem normalized_targets_valid (T : Nat) (rs : List Weighted) (hT : 0<T)
    (ho : WeightedOrder rootY rs) (hs : totalWeight rs=3*T) :
    ValidBounds rootY (targets sourceNu T rs) :=
  targets_valid_bounds sourceNu T rootY rs (Rat.le_of_lt sourceNu_bounds.1) hT rootY_upper ho
    (source_mass_bound T rs hT hs)

end ConvexUnfolding.SectionC.SourceTargetBounds
