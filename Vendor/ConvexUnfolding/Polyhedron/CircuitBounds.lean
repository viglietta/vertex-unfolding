module

public import ConvexUnfolding.Polyhedron.DividedDifference

/-!
# Algebraic value/first/second majorants with the original circuit recurrences

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The third majorant bounds twice the second divided difference. Its multiplication
and inverse recurrences are exactly the second-derivative recurrences.
The final quadratic coordinate error is an algebraic consequence at repeated
zero nodes, not an assumed Taylor estimate.
-/

@[expose] public section

namespace ConvexUnfolding.SectionC.CircuitBounds

open Lean.Grind ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)

/-- Symmetric rational interval bound, including the identically-zero bound. -/
def Bounded (x M : Rat) : Prop := -M≤x ∧ x≤M

theorem bounded_nonnegative (x M : Rat) (h : Bounded x M) : 0≤M := by
  unfold Bounded at h
  grind

theorem bounded_zero (M : Rat) (h : 0≤M) : Bounded 0 M := by
  unfold Bounded
  grind

theorem bounded_self (x : Rat) (hx : 0≤x) : Bounded x x := by
  unfold Bounded
  grind

theorem bounded_neg (x M : Rat) (h : Bounded x M) : Bounded (-x) M := by
  unfold Bounded at *
  grind

theorem bounded_mono (x M N : Rat) (h : Bounded x M) (hMN : M≤N) : Bounded x N := by
  unfold Bounded at *
  grind

theorem bounded_add (x y M N : Rat) (hx : Bounded x M) (hy : Bounded y N) :
    Bounded (x+y) (M+N) := by
  unfold Bounded at *
  grind

theorem bounded_mul (x y M N : Rat) (hx : Bounded x M) (hy : Bounded y N) :
    Bounded (x*y) (M*N) := by
  rcases hx with ⟨hx0,hx1⟩
  rcases hy with ⟨hy0,hy1⟩
  have hp0 := Rat.mul_nonneg (show 0≤M+x by grind) (show 0≤N+y by grind)
  have hp1 := Rat.mul_nonneg (show 0≤M-x by grind) (show 0≤N-y by grind)
  have hp2 := Rat.mul_nonneg (show 0≤M+x by grind) (show 0≤N-y by grind)
  have hp3 := Rat.mul_nonneg (show 0≤M-x by grind) (show 0≤N+y by grind)
  unfold Bounded
  grind

theorem bounded_scale (c x M : Rat) (hc : 0≤c) (hx : Bounded x M) :
    Bounded (c*x) (c*M) := bounded_mul c x c M (bounded_self c hc) hx

theorem bounded_sub (x y M N : Rat) (hx : Bounded x M) (hy : Bounded y N) :
    Bounded (x-y) (M+N) := by
  have h := bounded_add x (-y) M N hx (bounded_neg y N hy)
  have he : x-y=x+(-y) := by grind
  rw [he]
  exact h

theorem inverse_positive (x : Rat) (hx : 0<x) : 0<1/x := by
  rw [Rat.div_def,Rat.one_mul]
  exact Field.IsOrdered.inv_pos_iff.mpr hx

/-- Reciprocal order is proved from a positive denominator lower bound. -/
theorem positive_inverse_bound (x m : Rat) (hm : 0<m) (hx : m≤x) :
    Bounded (1/x) (1/m) := by
  have hxpos : 0<x := by grind
  have hix := inverse_positive x hxpos
  have him := inverse_positive m hm
  have hmul := Rat.mul_nonneg (show 0≤x-m by grind)
    (Rat.mul_nonneg (show 0≤1/x by grind) (show 0≤1/m by grind))
  have hx0 : x≠0 := by grind
  have hm0 : m≠0 := by grind
  have hid : (x-m)*((1/x)*(1/m))=1/m-1/x := by grind
  unfold Bounded
  rw [hid] at hmul
  grind

/-- Reciprocal bounds use either sign of the denominator, as the real code does. -/
theorem inverse_bound (x m : Rat) (hm : 0<m) (hx : m≤x ∨ x≤-m) :
    Bounded (1/x) (1/m) := by
  rcases hx with hp | hn
  · exact positive_inverse_bound x m hm hp
  · have h := positive_inverse_bound (-x) m hm (by grind)
    have he : -(1/(-x))=1/x := by grind
    rw [← he]
    exact bounded_neg _ _ h

/-- A quarter-baseline perturbation preserves the denominator's sign and
at least half its certified magnitude. -/
theorem denominator_lower_bound (base value L E : Rat)
    (hL : 0<L) (hb : L≤base ∨ base≤-L)
    (he : Bounded (value-base) E) (hE : E≤L/4) :
    L/2≤value ∨ value≤-(L/2) := by
  unfold Bounded at he
  rcases hb with hp | hn
  · left; grind
  · right; grind

theorem denominator_ne_zero (value L : Rat) (hL : 0<L)
    (h : L/2≤value ∨ value≤-(L/2)) : value≠0 := by
  rcases h with h | h <;> intro hz <;> grind

theorem inverse_from_quarter_error (base value L E : Rat)
    (hL : 0<L) (hb : L≤base ∨ base≤-L)
    (he : Bounded (value-base) E) (hE : E≤L/4) :
    value≠0 ∧ Bounded (1/value) (2/L) := by
  have hsep := denominator_lower_bound base value L E hL hb he hE
  have hbound := inverse_bound value (L/2) (by grind) hsep
  have hidentity : 1/(L/2)=2/L := by grind
  rw [hidentity] at hbound
  exact ⟨denominator_ne_zero value L hL hsep,hbound⟩

/-- A bound for each actual table slot; M2 bounds TWO times its second slot. -/
def TableBound (a : Table) (M0 M1 M2 : Rat) : Prop :=
  Bounded a.v0 M0 ∧ Bounded a.v1 M0 ∧ Bounded a.v2 M0 ∧
  Bounded a.d01 M1 ∧ Bounded a.d12 M1 ∧ Bounded (2*a.q012) M2

theorem tableBound_neg (a : Table) (M0 M1 M2 : Rat) (h : TableBound a M0 M1 M2) :
    TableBound a.neg M0 M1 M2 := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5⟩
  refine ⟨bounded_neg _ _ h0,bounded_neg _ _ h1,bounded_neg _ _ h2,
    bounded_neg _ _ h3,bounded_neg _ _ h4,?_⟩
  have h := bounded_neg _ _ h5
  simpa only [Table.neg,Rat.mul_neg] using h

theorem tableBound_add (a b : Table) (A0 A1 A2 B0 B1 B2 : Rat)
    (ha : TableBound a A0 A1 A2) (hb : TableBound b B0 B1 B2) :
    TableBound (a.add b) (A0+B0) (A1+B1) (A2+B2) := by
  rcases ha with ⟨a0,a1,a2,a3,a4,a5⟩
  rcases hb with ⟨b0,b1,b2,b3,b4,b5⟩
  refine ⟨bounded_add _ _ _ _ a0 b0,bounded_add _ _ _ _ a1 b1,
    bounded_add _ _ _ _ a2 b2,bounded_add _ _ _ _ a3 b3,
    bounded_add _ _ _ _ a4 b4,?_⟩
  have h := bounded_add _ _ _ _ a5 b5
  simpa only [Table.add,Rat.mul_add] using h

/-- The exact same product majorants as the reference program. -/
theorem tableBound_mul (a b : Table) (A0 A1 A2 B0 B1 B2 : Rat)
    (ha : TableBound a A0 A1 A2) (hb : TableBound b B0 B1 B2) :
    TableBound (a.mul b) (A0*B0) (A1*B0+A0*B1)
      (A2*B0+2*A1*B1+A0*B2) := by
  rcases ha with ⟨a0,a1,a2,a3,a4,a5⟩
  rcases hb with ⟨b0,b1,b2,b3,b4,b5⟩
  refine ⟨bounded_mul _ _ _ _ a0 b0,bounded_mul _ _ _ _ a1 b1,
    bounded_mul _ _ _ _ a2 b2,
    bounded_add _ _ _ _ (bounded_mul _ _ _ _ a3 b1) (bounded_mul _ _ _ _ a0 b3),
    bounded_add _ _ _ _ (bounded_mul _ _ _ _ a4 b2) (bounded_mul _ _ _ _ a1 b4),?_⟩
  have hleft := bounded_mul _ _ _ _ a5 b2
  have hmid := bounded_scale 2 (a.d01*b.d12) (A1*B1) (by decide)
    (bounded_mul _ _ _ _ a3 b4)
  have hright := bounded_mul _ _ _ _ a0 b5
  have h := bounded_add _ _ _ _ (bounded_add _ _ _ _ hleft hmid) hright
  have hv : 2*(a.mul b).q012=(2*a.q012)*b.v2+2*(a.d01*b.d12)+a.v0*(2*b.q012) := by
    unfold Table.mul
    grind
  rw [hv]
  have hm : A2*B0+2*A1*B1+A0*B2=(A2*B0+2*(A1*B1))+A0*B2 := by grind
  rw [hm]
  exact h

/-- The reciprocal majorants are exactly `D*M²` and `2*D²*M³+E*M²`. -/
theorem tableBound_inv (a : Table) (A0 D E M : Rat) (ha : TableBound a A0 D E)
    (h0 : Bounded (1/a.v0) M) (h1 : Bounded (1/a.v1) M) (h2 : Bounded (1/a.v2) M) :
    TableBound a.inv M (D*M*M) (2*D*D*M*M*M+E*M*M) := by
  rcases ha with ⟨a0,a1,a2,a3,a4,a5⟩
  refine ⟨h0,h1,h2,?_,?_,?_⟩
  · have h := bounded_mul _ _ _ _ (bounded_mul _ _ _ _ (bounded_neg _ _ a3) h0) h1
    have he : a.inv.d01=((-a.d01)*(1/a.v0))*(1/a.v1) := by
      unfold Table.inv
      simp only [Rat.div_def,Rat.inv_mul_rev]
      grind
    rw [he]
    exact h
  · have h := bounded_mul _ _ _ _ (bounded_mul _ _ _ _ (bounded_neg _ _ a4) h1) h2
    have he : a.inv.d12=((-a.d12)*(1/a.v1))*(1/a.v2) := by
      unfold Table.inv
      simp only [Rat.div_def,Rat.inv_mul_rev]
      grind
    rw [he]
    exact h
  · have hfirst := bounded_mul _ _ _ _
      (bounded_mul _ _ _ _
        (bounded_mul _ _ _ _
          (bounded_scale 2 (a.d01*a.d12) (D*D) (by decide)
            (bounded_mul _ _ _ _ a3 a4)) h0) h1) h2
    have hlast := bounded_mul _ _ _ _ (bounded_mul _ _ _ _ a5 h0) h2
    have h := bounded_sub _ _ _ _ hfirst hlast
    have he : 2*a.inv.q012=
        (((2*(a.d01*a.d12))*(1/a.v0))*(1/a.v1))*(1/a.v2)-
          ((2*a.q012)*(1/a.v0))*(1/a.v2) := by
      unfold Table.inv
      simp only [Rat.div_def,Rat.inv_mul_rev]
      grind
    rw [he]
    have hm : 2*D*D*M*M*M+E*M*M=((2*(D*D))*M)*M*M+(E*M)*M := by grind
    rw [hm]
    exact h

/-- The first divided-difference bound provides the actual denominator-domain
estimate used by every inverse node. No mean-value theorem is required. -/
theorem table_lipschitz_at_zero (e : Expr) (u : Rat) (t : Table) (M0 M1 M2 : Rat)
    (hu : 0≤u) (ht : e.table 0 0 u=some t) (hb : TableBound t M0 M1 M2) :
    Bounded (t.v2-t.v0) (u*M1) := by
  have hc := table_coherent e 0 0 u t ht
  have h := bounded_scale u t.d12 M1 hu hb.2.2.2.2.1
  have he : t.v2-t.v0=u*t.d12 := by rcases hc with ⟨h0,h1,h2⟩; grind
  rw [he]
  exact h

/-- Actual circuit coordinate error from its computed table and zero first jet,
with the SAME conservative M2 reserve as the previous derivative argument. -/
theorem coordinate_error (e : Expr) (u : Rat) (t : Table) (j : Jet) (M0 M1 M2 : Rat)
    (ht : e.table 0 0 u=some t) (hj : e.jet=some j) (hz : j.slope=0)
    (hb : TableBound t M0 M1 M2) :
    e.eval u=some t.v2 ∧ Bounded (t.v2-j.value) (M2*u*u) := by
  refine ⟨(table_values e 0 0 u t ht).2.2,?_⟩
  have he := exact_quadratic_remainder e u t j ht hj
  rw [hz] at he
  have hq2 := hb.2.2.2.2.2
  have hM : 0≤M2 := bounded_nonnegative _ _ hq2
  have hq : Bounded t.q012 M2 := by unfold Bounded at *; grind
  have huu : 0≤u*u := by
    by_cases hu : 0≤u
    · exact Rat.mul_nonneg hu hu
    · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)
  have h := bounded_scale (u*u) t.q012 M2 huu hq
  have he' : t.v2-j.value=(u*u)*t.q012 := by grind
  rw [he']
  have hm : M2*u*u=(u*u)*M2 := by grind
  rw [hm]
  exact h

end ConvexUnfolding.SectionC.CircuitBounds
