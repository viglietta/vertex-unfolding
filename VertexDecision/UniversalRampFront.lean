import VertexDecision.UniversalRampPrepare
import VertexDecision.UniversalFloorExact

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Branches Flare Outline DiskSection Cap.Links WallLine
open scoped Classical
section
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} {C g : R → V2} {t B : ℝ}
local notation "a" => A.plates.start
local notation "b" => A.root

structure South (A : Pins U K R) (g : R → V2) (t : ℝ) : Prop where
  pos : 0 < t
  east : (g A.root).1 = (g A.plates.start).1 + t
  north : (g A.root).2 = (g A.plates.start).2 + t
  low : ∀ x, x ≠ A.plates.start → (g A.root).2 ≤ (g x).2
  away : ∀ x, A.owner x ≠ A.owner A.root → (g A.root).2 < (g x).2

theorem pin_same (A : Pins U K R) (i : Bool) :
    A.owner (rootPin A i) = A.owner A.root := by
  cases i
  · exact (A.stays A.plates.start).symm.trans
      (congrArg A.owner (A.along.apply_symm_apply _))
  exact rfl

variable (s : South A g t) (q : A.Clean C g)

include s in
theorem South.size (i : Bool) :
    sq2 (g b - g (rootPin A i)) ≤ 2*t^2 := by
  cases i
  · change sq2 (g b - g a) ≤ _
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub,s.east,s.north]
    linarith
  change sq2 (g b - g b) ≤ _
  simp [sq2,dot2,sq_nonneg]

include q s in
theorem South.slant (x : R) (e : A.owner x = A.owner b) :
    (g x).1-(g b).1 ≤ (g x).2-(g b).2 := by
  by_cases p : x = a
  · rw [p,s.east,s.north]
    linarith
  by_cases j : x = b
  · simp only [j,sub_self,le_refl]
  have d : A.along a = b := A.along.apply_symm_apply _
  have pos := q.direct a x ((pin_same A false).trans e.symm) p (fun r => j (r.trans d))
  rw [d] at pos
  apply le_of_mul_le_mul_right _ s.pos
  simp only [Cell.turn,Plane.det,Prod.fst_sub,Prod.snd_sub,s.east,s.north] at pos ⊢
  linarith

variable [Fintype U] [Fintype R]

def margin (A : Pins U K R) (C : R → V2) := 8*(A.radius C+1)

include q in
theorem horizontal (x : R) : |(g x).1-(g b).1| ≤ A.radius C := by
  apply q.copy.travel Prod.fst _ x
  intro x y
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub]
  linarith [sq_nonneg (x.2-y.2)]

include q s in
theorem South.small : 8*(t+1) ≤ margin A C := by
  have k := (abs_le.mp (horizontal q a)).1
  unfold margin
  linarith only [s.east,k]

include q s in
theorem South.cover (wide : margin A C ≤ B) (x : R) (i : Bool) :
    polarity i*((g x).1-(g (rootPin A i)).1) < B := by
  have h := abs_le.mp (horizontal q x)
  have w := radius_one A C
  unfold margin at wide
  cases i
  · change -1*((g x).1-(g a).1) < B
    linarith only [w,h.1,wide,s.east,s.pos]
  change 1*((g x).1-(g b).1) < B
  linarith only [w,h.2,wide]

end
end VertexDecision.Cap.Pins.StripCore
