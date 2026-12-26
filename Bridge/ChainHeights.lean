import ConvexUnfolding.Polyhedron.Source.SourceReferenceCurvature
import ConvexUnfolding.Polyhedron.Source.SourceRounding

namespace Bridge.Chain
open ConvexUnfolding.SectionC
open SourceRounding SourceReferenceCurvature SourceReferenceGradients DyadicBounds
open Lean.Grind

def moment (xs : List Sample) : Rat := (xs.map fun x => x.1*x.2).sum

@[simp] theorem moment_cons (x : Sample) (xs : List Sample) :
    moment (x::xs) = x.1*x.2 + moment xs := by simp [moment]

def c (p : Nat) (xs : List Sample) := floorSqrt (moment xs / 2) p

def lift (a : Sample) (y u : Rat) : Sample :=
  (y, (y/a.1)*a.2 + (1-y/a.1)*u)

def draw (p : Nat) (z : Rat) (a : Sample) : List Sample → List Sample
  | [] => []
  | x::xs =>
    let b := lift a x.1 (z*c p (x::xs))
    b :: draw p z b xs

@[simp] theorem draw_y (p : Nat) (z : Rat) (a : Sample) (xs : List Sample) :
    (draw p z a xs).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing a with
  | nil => rfl
  | cons _ _ ih => simp [draw,lift,ih]

@[simp] theorem c_nil (p : Nat) : c p [] = 0 := by
  have e := floorSqrt_bounds 0 p (Rat.le_refl)
  simp only [c,moment,List.map_nil,List.sum_nil,show (0:Rat)/2 = 0 by grind]
  have nn := e.1
  have up := e.2.1
  by_cases h : 0 < floorSqrt 0 p
  · have := Rat.mul_pos h h; grind only
  · grind only

theorem c_error (p : Nat) (xs : List Sample) (lo : 0 ≤ moment xs) (hi : moment xs ≤ 2) :
    0 ≤ c p xs ∧ 0 ≤ moment xs - 2*c p xs*c p xs ∧
    moment xs - 2*c p xs*c p xs < 6*radius p := by
  have a : 0 ≤ moment xs / 2 := by grind
  have b : moment xs / 2 ≤ 1 := by grind
  have h := floorSqrt_unit_error _ p a b
  refine ⟨(floorSqrt_bounds _ p a).1, ?_, ?_⟩
  · grind [c]
  · have hh : 3 / (2:Rat)^p = 3*radius p := by
      simp [Rat.div_def,radius,power]
    rw [hh] at h
    unfold c
    grind only

def coefficient (p : Nat) (x : Sample) (xs : List Sample) : Rat :=
  2*(c p (x::xs)*c p (x::xs) - c p xs*c p xs)/x.1

theorem accuracy {p : Nat} {x : Sample} {xs : List Sample}
    (hy : 0 < x.1) (min : 6*radius p < x.1*x.2)
    (lo : 0 ≤ moment xs) (hi : moment (x::xs) ≤ 2) :
    0 < coefficient p x xs ∧ 0 ≤ c p xs ∧ c p xs < c p (x::xs) ∧
    -(6*radius p) < x.1 * (coefficient p x xs - x.2) ∧
    x.1 * (coefficient p x xs - x.2) < 6*radius p := by
  have rm := radius_pos p
  have eq := moment_cons x xs
  obtain ⟨u,al,ah⟩ := c_error p (x::xs) (by grind only) hi
  obtain ⟨v,bl,bh⟩ := c_error p xs lo (by grind only)
  have diff : 0 < 2*(c p (x::xs)*c p (x::xs)-c p xs*c p xs) := by grind only
  have pos : 0 < coefficient p x xs :=
    Rat.mul_pos diff (Rat.inv_pos.mpr hy)
  have step : c p xs < c p (x::xs) := by
    apply Classical.byContradiction
    intro h
    have e : c p (x::xs) ≤ c p xs := by grind only
    have sa := Rat.mul_le_mul_of_nonneg_right e u
    have sb := Rat.mul_le_mul_of_nonneg_left e v
    grind only
  refine ⟨pos,v,step,?_⟩
  have mul : x.1 * coefficient p x xs = 2*(c p (x::xs)*c p (x::xs)-c p xs*c p xs) := by
    rw [Rat.mul_comm,coefficient,Rat.div_mul_cancel (Rat.ne_of_gt hy)]
  grind only

theorem birth (a : Sample) (y u : Rat) (hy : 0 < y) (hlt : y < a.1) :
    initialCurvature a (lift a y u) = 2*u*u/y := by
  have ha : 0 < a.1 := by grind only
  have hq : y/a.1 < 1 := (Rat.div_lt_iff ha).mpr (by grind)
  have hne : 1-y/a.1 ≠ 0 := by grind
  unfold initialCurvature birthRelief
  rw [birthFactor_formula _ _ (Rat.ne_of_gt ha)]
  simp only [lift]
  grind

theorem realized (p : Nat) (z : Rat) (a x : Sample) (xs : List Sample)
    (hy : 0 < x.1) (hlt : x.1 < a.1) (ho : YOrder x xs) :
    let b := lift a x.1 (z*c p (x::xs))
    curvatureAt a b (draw p z b xs) = z*z*coefficient p x xs := by
  intro b
  have h : initialCurvature a b = 2*(z*c p (x::xs))*(z*c p (x::xs))/x.1 :=
    birth _ _ _ hy hlt
  cases xs with
  | nil =>
    simp only [draw, curvatureAt,h,coefficient,c_nil]
    grind
  | cons t ts =>
    have ty := yorder_positive t ts ho.2
    have tl : t.1 < b.1 := ho.1
    simp only [draw,curvatureAt,h,birth b t.1 _ ty tl,coefficient]
    change 2*(z*c p (x::t::ts))*(z*c p (x::t::ts))/x.1 -
      (t.1/x.1)*(2*(z*c p (t::ts))*(z*c p (t::ts))/t.1) = _
    grind

theorem ordered (p : Nat) (z : Rat) (a : Sample) (xs : List Sample)
    (ho : YOrder a xs) : YOrder a (draw p z a xs) := by
  induction xs generalizing a with
  | nil => exact ho
  | cons x xs ih =>
    refine ⟨ho.1, ih _ ?_⟩
    cases xs <;> exact ho.2

theorem positive {p : Nat} {z : Rat} (hz : 0 < z) (a : Sample) (xs : List Sample)
    (ho : YOrder a xs) (min : ∀ x ∈ xs, 6*radius p < x.1*x.2)
    (hi : moment xs ≤ 2) : PositiveCurvatures a (draw p z a xs) := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    have hy := yorder_positive x xs ho.2
    have low := min x (by simp)
    have rm := radius_pos p
    have tail : ∀ x ∈ xs, 6*radius p < x.1*x.2 :=
      fun u hu => min _ (List.mem_cons_of_mem _ hu)
    have lo : 0 ≤ moment xs := by
      clear ih ho min hi
      induction xs with
      | nil => exact Rat.le_refl
      | cons u us rest =>
        have m := tail u (by simp)
        have a' := rest (fun v hv => tail _ (List.mem_cons_of_mem _ hv))
        rw [moment_cons]
        grind only
    have pos := (accuracy hy low lo hi).1
    let b := lift a x.1 (z*c p (x::xs))
    change 0 < curvatureAt a b (draw p z b xs) ∧ PositiveCurvatures b (draw p z b xs)
    constructor
    · rw [show curvatureAt a b (draw p z b xs) = _ from realized p z a x xs hy ho.1 ho.2]
      exact Rat.mul_pos (Rat.mul_pos hz hz) pos
    · have ht : YOrder b xs := by cases xs <;> exact ho.2
      rw [moment_cons] at hi
      exact ih _ ht tail (by grind only)

theorem separated {p : Nat} {z : Rat} (hz : 0 < z) (a : Sample) (xs : List Sample)
    (ho : YOrder a xs) (min : ∀ x ∈ xs, 6*radius p < x.1*x.2)
    (hi : moment xs ≤ 2) :
    Separated (firstGradient a (draw p z a xs)) (tailGradients a (draw p z a xs)) :=
  positive_curvatures_separated _ _ (ordered _ _ _ _ ho) (positive hz _ _ ho min hi)

end Bridge.Chain
