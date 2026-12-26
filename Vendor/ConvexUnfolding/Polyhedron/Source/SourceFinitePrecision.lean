module

public import ConvexUnfolding.Polyhedron.Source.SourceTargetBounds

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The actual source rounding loop has a computed finite precision bound. Every
successful relief/error test is tied to the actual integer-square-root output;
first-success retry semantics and the exact sixteen-bit increment are proved. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceFinitePrecision
open Lean.Grind
open SourceTargets SourceTargetBounds SourceHeightCompiler SourceRounding
  CircuitBounds DyadicBounds
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)

def requiredPrecision (previousY tolerance : Rat) : List Target → Nat
  | [] => 0
  | r::rs => max (requiredBits (factor previousY r.item.y) tolerance)
      (requiredPrecision r.item.y tolerance rs)

/-- Original initial precision, including the SectionA compression term. -/
def initialBits (T N L : Nat) : Nat := 2048+8*bitLength T+8*bitLength N+8*L

def retryCount (need : Nat) : Nat := (need+15)/16

/-- The exact nonempty-list min-relief/max-error test, expressed equivalently
as a conjunction over the actual list. The constructor supplies nonemptiness. -/
def accept (previousY : Rat) (bits : Nat) (tolerance : Rat) : List Target → Bool
  | [] => true
  | r::rs => decide (0<(roundedInput previousY bits r).2) &&
      (decide (r.wanted-actualInitial previousY bits r<tolerance) &&
        accept r.item.y bits tolerance rs)

/-- The literal first-success search at increments of sixteen bits, with a
finite fuel bound subsequently proved sufficient. -/
def retry (y tolerance : Rat) (rs : List Target) (bits : Nat) : Nat → Option Nat
  | 0 => if accept y bits tolerance rs=true then some bits else none
  | fuel+1 => if accept y bits tolerance rs=true then some bits
      else retry y tolerance rs (bits+16) fuel

def precisionSearch (y tolerance : Rat) (rs : List Target) (start : Nat) : Option Nat :=
  retry y tolerance rs start (retryCount (requiredPrecision y tolerance rs))

theorem precision_errors (y : Rat) (bits : Nat) (tol : Rat) (rs : List Target)
    (hv : ValidBounds y rs) (ht : 0<tol)
    (hb : requiredPrecision y tol rs≤bits) : Errors y bits tol rs := by
  induction rs generalizing y with
  | nil => trivial
  | cons r rs ih =>
    change max (requiredBits (factor y r.item.y) tol) (requiredPrecision r.item.y tol rs)≤bits at hb
    have hh : requiredBits (factor y r.item.y) tol≤bits :=
      Nat.le_trans (Nat.le_max_left _ _) hb
    have htail : requiredPrecision r.item.y tol rs≤bits :=
      Nat.le_trans (Nat.le_max_right _ _) hb
    exact ⟨initial_curvature_error_lt (factor y r.item.y) r.wanted tol bits
      hv.1 hv.2.1 hv.2.2.1 ht hh,ih r.item.y hv.2.2.2 htail⟩

theorem root_positive_from_error (c wanted tolerance : Rat) (bits : Nat)
    (hc : 0<c) (hw : 0≤wanted) (ht : tolerance<wanted)
    (he : wanted-floorSqrt (c*wanted) bits*floorSqrt (c*wanted) bits/c<tolerance) :
    0<floorSqrt (c*wanted) bits := by
  have hr := (floorSqrt_bounds (c*wanted) bits (Rat.mul_nonneg (Rat.le_of_lt hc) hw)).1
  have hp : 0<floorSqrt (c*wanted) bits*floorSqrt (c*wanted) bits/c := by grind
  have hn : floorSqrt (c*wanted) bits≠0 := by
    intro hz
    rewrite [hz] at hp
    grind
  grind

theorem accept_complete (y : Rat) (bits : Nat) (tol : Rat) (rs : List Target)
    (hv : ValidBounds y rs) (he : Errors y bits tol rs)
    (hw : ∀r, r∈rs → tol<r.wanted) : accept y bits tol rs=true := by
  induction rs generalizing y with
  | nil => rfl
  | cons r rs ih =>
    have hp := root_positive_from_error (factor y r.item.y) r.wanted tol bits
      hv.1 hv.2.1 (hw r (by simp)) he.1.2
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hp,he.1.2,ih r.item.y hv.2.2.2 he.2 (fun t ht => hw t (List.mem_cons_of_mem _ ht))⟩

/-- Acceptance supplies its actual strict error/positive-relief facts. The
nonnegative error is a theorem of integer square-root rounding at every precision. -/
theorem accept_properties (y : Rat) (bits : Nat) (tol : Rat) (rs : List Target)
    (hv : ValidBounds y rs) (ha : accept y bits tol rs=true) :
    Errors y bits tol rs ∧ ∀ r, r∈roundedInputs y bits rs → 0<r.2 := by
  induction rs generalizing y with
  | nil => exact ⟨True.intro,by intro r hr; cases hr⟩
  | cons r rs ih =>
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ha
    have htail := ih r.item.y hv.2.2.2 ha.2.2
    have he := initial_curvature_error (factor y r.item.y) r.wanted bits hv.1 hv.2.1 hv.2.2.1
    refine ⟨⟨⟨he.1,ha.2.1⟩,htail.1⟩,?_⟩
    intro t ht
    change t∈roundedInput y bits r::roundedInputs r.item.y bits rs at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ha.1
    · exact htail.2 t ht

/-- Every returned precision is the first accepting point on the original
sixteen-bit retry grid, not an arbitrary sufficiently small error witness. -/
theorem retry_spec (y tol : Rat) (rs : List Target) (start fuel bits : Nat)
    (hr : retry y tol rs start fuel=some bits) :
    ∃ k, k≤fuel ∧ bits=start+16*k ∧ accept y bits tol rs=true ∧
      ∀ j, j<k → accept y (start+16*j) tol rs=false := by
  induction fuel generalizing start with
  | zero =>
    by_cases ha : accept y start tol rs=true
    · have he : start=bits := Option.some.inj (by simpa [retry,ha] using hr)
      subst bits
      exact ⟨0,Nat.le_refl 0,by omega,ha,by intro j hj; omega⟩
    · simp [retry,ha] at hr
  | succ fuel ih =>
    by_cases ha : accept y start tol rs=true
    · have he : start=bits := Option.some.inj (by simpa [retry,ha] using hr)
      subst bits
      exact ⟨0,by omega,by omega,ha,by intro j hj; omega⟩
    · have hr' : retry y tol rs (start+16) fuel=some bits := by
        simpa [retry,ha] using hr
      obtain ⟨k,hk,hbits,haccept,hfirst⟩ := ih (start+16) hr'
      refine ⟨k+1,by omega,by omega,haccept,?_⟩
      intro j hj
      cases j with
      | zero =>
        have hfalse : accept y start tol rs=false := by
          cases h : accept y start tol rs with
          | false => rfl
          | true => exact False.elim (ha h)
        simpa only [Nat.mul_zero,Nat.add_zero] using hfalse
      | succ j =>
        have hj' : j<k := by omega
        have heq : start+16*(j+1)=(start+16)+16*j := by omega
        rewrite [heq]
        exact hfirst j hj'

theorem retry_exists (y tol : Rat) (rs : List Target) (start fuel : Nat)
    (hv : ValidBounds y rs) (ht : 0<tol) (hw : ∀r, r∈rs → tol<r.wanted)
    (hb : requiredPrecision y tol rs≤start+16*fuel) :
    ∃ bits, retry y tol rs start fuel=some bits := by
  induction fuel generalizing start with
  | zero =>
    have hbits : requiredPrecision y tol rs≤start := by omega
    have ha := accept_complete y start tol rs hv (precision_errors y start tol rs hv ht hbits) hw
    exact ⟨start,by simp [retry,ha]⟩
  | succ fuel ih =>
    by_cases ha : accept y start tol rs=true
    · exact ⟨start,by simp [retry,ha]⟩
    · obtain ⟨bits,hr⟩ := ih (start+16) (by omega)
      exact ⟨bits,by simpa [retry,ha] using hr⟩

/-- Computed max precision gives a sufficient finite number of the original
retries, preserving first-success semantics and exposing actual proof outputs. -/
theorem precisionSearch_success (y tol : Rat) (rs : List Target) (start : Nat)
    (hv : ValidBounds y rs) (ht : 0<tol) (hw : ∀r, r∈rs → tol<r.wanted) :
    ∃ bits, precisionSearch y tol rs start=some bits ∧ accept y bits tol rs=true ∧
      Errors y bits tol rs ∧ (∀r, r∈roundedInputs y bits rs → 0<r.2) ∧
      ∃ k, k≤retryCount (requiredPrecision y tol rs) ∧ bits=start+16*k ∧
        ∀ j, j<k → accept y (start+16*j) tol rs=false := by
  have hb : requiredPrecision y tol rs≤start+16*retryCount (requiredPrecision y tol rs) := by
    unfold retryCount
    omega
  obtain ⟨bits,hr⟩ := retry_exists y tol rs start _ hv ht hw hb
  obtain ⟨k,hk,hbits,ha,hfirst⟩ := retry_spec y tol rs start _ bits hr
  have hp := accept_properties y bits tol rs hv ha
  exact ⟨bits,hr,ha,hp.1,hp.2,k,hk,hbits,hfirst⟩

theorem targets_wanted_above (nu : Rat) (T : Nat) (y tol : Rat) (rs : List Weighted)
    (hn : 0<nu) (hT : 0<T) (hw : ∀r, r∈rs → 0<r.weight)
    (ho : WeightedOrder y rs) (htol : tol<nu/(T:Rat)) :
    ∀r, r∈targets nu T rs → tol<r.wanted := by
  intro r hr
  have hitem : r.item∈rs := by
    rewrite [←targets_items nu T rs]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have hmass := mass_lower nu T r.item hn hT (hw r.item hitem)
  have hwanted := (target_wanted_bounds nu T y rs (Rat.le_of_lt hn) hT ho r hr).2.1
  grind

end ConvexUnfolding.SectionC.SourceFinitePrecision
