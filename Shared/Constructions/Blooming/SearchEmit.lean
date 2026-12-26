import Blooming.SearchLift

namespace Bloom.Search
open Spatial
variable {n : Nat}

inductive Mode where | strict | weak
  deriving DecidableEq

def interval (n : Nat) : Block n :=
  [⟨.le,.zero,clock n⟩,⟨.le,clock n,.one⟩]

def support (m : Mode) (l : Bool) (f g : Face n) : Block n :=
  [⟨if m = .weak ∧ g ≠ f then .lt else .le,
    inner (unitForm g) (localPt true l f),unitOffset g⟩]

def material (m : Mode) (l : Bool) (f : Face n) : Block n :=
  equal (localPt false l f) (localPt true l f) ++
    [⟨.eq,inner (unitForm f) (localPt true l f),unitOffset f⟩] ++
    every (support m l f)

def separate (m : Mode) (f g : Face n) : Block n :=
  match m with
  | .strict =>
    let u := minus (localPt false false (0 : Face n)) (localPt false true 0)
    [⟨.lt,.zero,inner u u⟩]
  | .weak => [⟨.lt,.zero,if f = g then .zero else .one⟩]

def reading (m : Mode) (f g : Face n) : Block n :=
  material m false f ++ material m true g ++ separate m f g ++
    equal (localPt true false 0) (localPt true true 0)

def branch (tr : Tree n) (m : Mode) (s : Pose n) (i : Fin n) (f g : Face n) :=
  interval n ++ every normalize ++ links tr s i ++ reading m f g

noncomputable section
variable {r : Packet n} {D : Solid n}

def fits (D : Solid n) (m : Mode) (f : Face n) (x : V) :=
  D.onFace f x ∧ (m = .weak → D.inside f x)

def before (m : Mode) (f g : Face n) (x y : V) : Prop :=
  match m with
  | .strict => x ≠ y
  | .weak => f ≠ g

theorem interval_iff (d : Table n) (v : Env n) :
    Holds d v (interval n) ↔ 0 ≤ eval d v (clock n) ∧ eval d v (clock n) ≤ 1 := by
  simp [Holds,interval,Cmp.holds]; rfl

theorem material_iff (v : Env n) (c : Calibrated r D v) (m : Mode) (l : Bool) (f : Face n) :
    Holds r.data v (material m l f) ↔
      positions r.data v false l f = positions r.data v true l f ∧
      fits D m f (positions r.data v true l f) := by
  rw [material,append,append,equal_iff,singleton,all_iff]
  simp only [support,singleton,eval_inner,(c _).1,(c _).2]
  cases m
  · simp [Cmp.holds,fits,Solid.onFace,Solid.contains,positions,and_assoc,and_comm]
  · simp only [Cmp.holds]
    constructor
    · rintro ⟨⟨x,y⟩,h⟩
      have closed : D.onFace f (positions r.data v true l f) := by
        refine ⟨?_,y⟩
        intro j
        by_cases e : j = f
        · subst j; exact le_of_eq y
        · exact le_of_lt (by simpa [e,Cmp.holds,positions] using h j)
      refine ⟨x,closed,fun _ => ⟨closed,?_⟩⟩
      intro j e
      simpa [e,Cmp.holds,positions] using h j
    · rintro ⟨x,w,inside⟩
      refine ⟨⟨x,w.2⟩,?_⟩
      intro j
      by_cases e : j = f
      · simpa [e,Cmp.holds,positions] using w.1 j
      · simpa [e,Cmp.holds,positions] using (inside rfl).2 j e

theorem positive (x y : V) : 0 < dot (x-y) (x-y) ↔ x ≠ y := by
  constructor
  · rintro h rfl
    simp [dot] at h
  · intro h
    exact lt_of_le_of_ne (nonneg (x-y)) (fun e => h (sub_eq_zero.mp (sq_zero e.symm)))

theorem separate_iff (d : Table n) (v : Env n) (m : Mode) (f g : Face n) :
    Holds d v (separate m f g) ↔
      before m f g (positions d v false false 0) (positions d v false true 0) := by
  cases m
  · rw [separate,singleton,eval_inner,vec_minus]
    exact positive _ _
  · rw [separate,singleton,before]
    by_cases e : f = g <;> simp [e,Cmp.holds,eval]

theorem reading_iff (v : Env n) (c : Calibrated r D v) (m : Mode) (f g : Face n) :
    let x := positions r.data v
    Holds r.data v (reading m f g) ↔
      (x false false f = x true false f ∧ fits D m f (x true false f)) ∧
      (x false true g = x true true g ∧ fits D m g (x true true g)) ∧
      before m f g (x false false 0) (x false true 0) ∧ x true false 0 = x true true 0 := by
  simp only [reading,append,material_iff v c,separate_iff,equal_iff,and_assoc]
  rfl

end
end Bloom.Search
