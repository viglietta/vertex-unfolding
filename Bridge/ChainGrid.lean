import Bridge.ChainHeights
import ConvexUnfolding.Polyhedron.Source.SourcePlacement

namespace Bridge.Chain
open ConvexUnfolding.SectionC
open SourceReferenceGradients SourceReferenceCurvature SourcePlacement DyadicBounds
open Lean.Grind

def grid (p : Nat) (y : Rat) : List Rat → List Sample
  | [] => []
  | k::ks => (y,k)::grid p (y-radius p) ks

theorem grid_ordinate (p : Nat) (y : Rat) (ks : List Rat) {x : Sample}
    (mem : x ∈ grid p y ks) :
    y - (ks.length : Rat) * radius p < x.1 ∧ x.1 ≤ y ∧ x.2 ∈ ks := by
  have rp := radius_pos p
  induction ks generalizing y with
  | nil => contradiction
  | cons k ks ih =>
    rw [grid] at mem
    rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    rcases List.mem_cons.mp mem with rfl|h
    · have a : 0 ≤ (ks.length : Rat) := Rat.natCast_nonneg
      have t := Rat.mul_nonneg a (Rat.le_of_lt rp)
      exact ⟨by dsimp only; grind only,Rat.le_refl,List.mem_cons_self⟩
    · obtain ⟨lo,hi,inside⟩ := ih _ h
      exact ⟨by grind only,by grind only,List.mem_cons_of_mem _ inside⟩

theorem grid_order (p : Nat) (a : Sample) (y : Rat) (ks : List Rat)
    (top : y < a.1) (bottom : (ks.length : Rat)*radius p < y) :
    YOrder a (grid p y ks) := by
  induction ks generalizing y a with
  | nil =>
    change 0 < a.1
    simp only [List.length_nil,Rat.natCast_ofNat,Rat.zero_mul] at bottom
    grind only
  | cons k ks ih =>
    rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat] at bottom
    have rp := radius_pos p
    exact ⟨top,ih (y,k) _ (by dsimp only; grind only) (by grind only)⟩

theorem grid_moment (p : Nat) (y : Rat) (ks : List Rat)
    (pos : ∀ k ∈ ks, 0 ≤ k) :
    moment (grid p y ks) ≤ y*ks.sum := by
  induction ks generalizing y with
  | nil => simp [grid,moment]
  | cons k ks ih =>
    have tail := fun v (h : v ∈ ks) => pos v (List.mem_cons_of_mem k h)
    have h := ih (y-radius p) tail
    have nn : 0 ≤ ks.sum := by
      clear ih pos h
      induction ks with
      | nil => exact Rat.le_refl
      | cons x xs sub =>
        rw [List.sum_cons]
        exact Rat.add_nonneg (tail x (by simp)) (sub (fun i hi => tail _ (List.mem_cons_of_mem x hi)))
    have u := Rat.mul_nonneg (radius_nonneg p) nn
    rw [grid,moment_cons,List.sum_cons]
    dsimp only
    grind only

theorem fine {p b n : Nat} (prec : 1000+b ≤ p) (low : n ≤ 2^b) :
    (n : Rat)*radius p ≤ radius 1000 := by
  have nle : (n:Rat) ≤ power b := by unfold power; exact_mod_cast low
  have mul := Rat.mul_le_mul_of_nonneg_right nle (radius_nonneg p)
  have prod := Rat.mul_le_mul_of_nonneg_left (radius_mono _ _ prec) (power_nonneg b)
  have eq : power b * radius (1000+b) = radius 1000 := by
    have eq' := radius_power (1000+b)
    rw [power_add] at eq'
    have eq0 := radius_power 1000
    have ne := power_ne_zero 1000
    grind only
  rw [eq] at prod
  exact Rat.le_trans mul prod

theorem smallest {p b T : Nat} (pos : 0 < T) (prec : 1000+b ≤ p) (bound : T ≤ 2^b) :
    6*radius p < (centerY/2)*(radius 600/(T:Rat)) := by
  have tp := Rat.natCast_pos.mpr pos
  have a := fine prec bound
  have strict : 6*radius 1000 < (centerY/2)*radius 600 := by decide +kernel
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt tp)
  rw [Rat.mul_assoc (centerY/2),Rat.div_mul_cancel (Rat.ne_of_gt tp)]
  grind only

theorem checked {p b T : Nat} (pos : 0 < T) (prec : 1000+b ≤ p) (bound : T ≤ 2^b)
    (ks : List Rat) (length : ks.length ≤ 2^b)
    (lo : ∀ k ∈ ks, radius 600 / (T:Rat) ≤ k)
    (mass : ks.sum = 3*radius 600) :
    let xs := grid p centerY ks
    YOrder (rootY,0) xs ∧ (∀ x ∈ xs, 6*radius p < x.1*x.2) ∧ moment xs ≤ 2 := by
  have tp := Rat.natCast_pos.mpr pos
  have wp : 0 < radius 600/(T:Rat) := Rat.mul_pos (radius_pos 600) (Rat.inv_pos.mpr tp)
  have cl : radius 1000 < centerY/2 := by decide +kernel
  have cp := fixed_center_bounds.1
  have fine' := fine prec length
  refine ⟨grid_order _ _ _ _ fixed_center_bounds.2 (by grind),?_,?_⟩
  · intro x hx
    obtain ⟨y,_,k⟩ := grid_ordinate p centerY ks hx
    have xlo : centerY/2 ≤ x.1 := by grind
    have a := Rat.mul_le_mul_of_nonneg_right xlo (Rat.le_of_lt wp)
    have d := Rat.mul_le_mul_of_nonneg_left (lo x.2 k) (show 0 ≤ x.1 by grind)
    have := smallest pos prec bound
    grind only
  · have mm := grid_moment p centerY ks
      (fun k h => Rat.le_trans (Rat.le_of_lt wp) (lo k h))
    rw [mass] at mm
    exact Rat.le_trans mm (by decide +kernel)

end Bridge.Chain
