module

public import ConvexUnfolding.Input.TriangleEdges

/-!
# Finite supporting-plane perturbation without an oracle

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.FinitePlanePerturb

open Lean.Grind Std TriangleSemantics
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A nonempty finite list has a member minimizing any ordered-field score. -/
theorem finite_min_member {α : Type v} (xs : List α) (f : α → K) (hne : xs≠[]) :
    ∃x, x∈xs ∧ ∀y, y∈xs → f x≤f y := by
  classical
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    by_cases hz : xs=[]
    · subst xs
      refine ⟨x,by simp,?_⟩
      intro y hy
      have hyx : y=x := by simpa using hy
      rw [hyx]
      exact Std.le_refl _
    · obtain ⟨z,hz,hmin⟩ := ih hz
      by_cases hx : f x≤f z
      · refine ⟨x,by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Std.le_refl _
        · have hh := hmin y hy
          grind
      · have hzx : f z≤f x := by grind
        refine ⟨z,by simp [hz],?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hzx
        · exact hmin y hy

/-- A strictly positive rational/field margin can be chosen below finitely many
strictly positive bounds, including the empty constraint list. -/
theorem finite_positive_below {α : Type v} (xs : List α) (f : α → K)
    (hp : ∀x, x∈xs → 0<f x) : ∃ε : K, 0<ε ∧ ∀x, x∈xs → ε<f x := by
  classical
  induction xs with
  | nil => exact ⟨1,by grind,by simp⟩
  | cons x xs ih =>
    obtain ⟨ε,hε,hbound⟩ := ih (fun y hy => hp y (by simp [hy]))
    have hx := hp x (by simp)
    have htwo : 0<(2:K) := by grind
    by_cases hxe : f x≤ε
    · have hhalf : 0<f x/2 := positive_division hx htwo
      have hlt : f x/2<f x := by grind
      refine ⟨f x/2,hhalf,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlt
      · have hh := hbound y hy
        grind
    · have hex : ε<f x := by grind
      have hhalf : 0<ε/2 := positive_division hε htwo
      have hlt : ε/2<ε := by grind
      refine ⟨ε/2,hhalf,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · grind
      · have hh := hbound y hy
        grind

/-- Rotate a finite supporting inequality until a new positive-slope row becomes
tight. The parameter is a minimum of actual positive score ratios. -/
theorem rotate_to_contact {α : Type v} (xs : List α) (s t : α → K)
    (hs : ∀x, x∈xs → s x≤0)
    (hst : ∀x, x∈xs → 0<t x → s x<0)
    (hpos : ∃x, x∈xs ∧ 0<t x) :
    ∃τ : K, 0<τ ∧ (∀x, x∈xs → s x+τ*t x≤0) ∧
      ∃x, x∈xs ∧ 0<t x ∧ s x+τ*t x=0 := by
  classical
  let ys := xs.filter (fun x => decide (0<t x))
  have hyne : ys≠[] := by
    obtain ⟨x,hx,ht⟩ := hpos
    have hm : x∈ys := by simp [ys,hx,ht]
    intro h
    simp [h] at hm
  obtain ⟨y,hy,hmin⟩ := finite_min_member ys (fun x => -s x/t x) hyne
  have hym := List.mem_filter.mp hy
  have hypos : 0<t y := by simpa using hym.2
  have hys := hst y hym.1 hypos
  have hτ : 0< -s y/t y := positive_division (by grind) hypos
  refine ⟨-s y/t y,hτ,?_,y,hym.1,hypos,?_⟩
  · intro x hx
    by_cases ht : 0<t x
    · have hxm : x∈ys := by simp [ys,hx,ht]
      have hle := hmin x hxm
      have hprod := OrderedRing.mul_nonneg (show 0≤ -s x/t x-(-s y/t y) from by grind)
        (Preorder.le_of_lt ht)
      have htn : t x≠0 := by grind
      have hid : (-s x/t x)*t x= -s x := by grind
      grind
    · have ht' : t x≤0 := by grind
      have hprod := OrderedRing.mul_nonneg (Preorder.le_of_lt hτ) (show 0≤ -t x from by grind)
      have hsx := hs x hx
      grind
  · have hyn : t y≠0 := by grind
    grind

/-- A sufficiently small positive perturbation preserves every strict row and
leaves precisely the rows whose original value and slope were both zero. -/
theorem small_preserves_zero_set {α : Type v} (xs : List α) (s t : α → K)
    (hs : ∀x, x∈xs → s x≤0)
    (hz : ∀x, x∈xs → s x=0 → t x≤0) :
    ∃ε : K, 0<ε ∧ ∀x, x∈xs →
      s x+ε*t x≤0 ∧ (s x+ε*t x=0 ↔ s x=0 ∧ t x=0) := by
  classical
  let ys := xs.filter (fun x => decide (0<t x))
  have hneg : ∀x, x∈ys → s x<0 := by
    intro x hx
    obtain ⟨hxm,hxt⟩ := List.mem_filter.mp hx
    have ht : 0<t x := by simpa using hxt
    have hle := hs x hxm
    have hne : s x≠0 := by intro he; have hh := hz x hxm he; grind
    grind
  obtain ⟨ε,hε,hbound⟩ := finite_positive_below ys (fun x => -s x/t x) (by
    intro x hx
    have hxm := List.mem_filter.mp hx
    exact positive_division (by have hh := hneg x hx; grind) (by simpa using hxm.2))
  refine ⟨ε,hε,?_⟩
  intro x hx
  by_cases ht : 0<t x
  · have hxm : x∈ys := by simp [ys,hx,ht]
    have hb := hbound x hxm
    have hprod := OrderedRing.mul_pos (show 0< -s x/t x-ε from by grind) ht
    have htn : t x≠0 := by grind
    have hid : (-s x/t x)*t x= -s x := by grind
    have hstrict : s x+ε*t x<0 := by grind
    have hsn := hneg x hxm
    refine ⟨Preorder.le_of_lt hstrict,?_⟩
    constructor
    · intro he
      have hf : False := by grind
      exact hf.elim
    · intro he
      have hf : False := by grind
      exact hf.elim
  · have ht' : t x≤0 := by grind
    have hsx := hs x hx
    have hprod := OrderedRing.mul_nonneg (Preorder.le_of_lt hε) (show 0≤ -t x from by grind)
    have hp : ε*t x≤0 := by grind
    refine ⟨by grind,?_⟩
    constructor
    · intro he
      have hs0 : s x=0 := by grind
      have hp0 : ε*t x=0 := by grind
      have ht0 : t x=0 := by
        rcases Field.of_mul_eq_zero hp0 with h | h
        · grind
        · exact h
      exact ⟨hs0,ht0⟩
    · rintro ⟨hs0,ht0⟩
      rw [hs0,ht0]
      grind

end ConvexUnfolding.FinitePlanePerturb
