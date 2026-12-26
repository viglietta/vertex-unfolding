import VertexDecision.UniversalPhysicalHingePins

noncomputable section
namespace VertexDecision.Universal.PhysicalHinge
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (Member rate read unit)
open Ten Ten.Contact Ten.End
open Lock

variable {d δ s h : ℝ} {p b o l r : V2} {u : ℤ}

theorem tip_lane (a : Range d δ) (i : Fin 9) : |(tipPlate d δ i).1| ≤ 3/4 := by
  have m := mul_nonneg a.bend_pos.le a.low.le
  have n := mul_nonneg a.bend_pos.le a.pos.le
  have k := mul_le_mul_of_nonneg_left a.top a.bend_pos.le
  have v := mul_le_mul_of_nonneg_left a.small a.bend_pos.le
  fin_cases i <;> norm_num [tipPlate,End.shape,End.expand,End.tether,End.front,pointed,frac,Ten.End.bend,
    Fin.reduceAdd,Fin.reduceFinMk,abs_le] <;>
    constructor <;> linarith only [m,n,k,v,a.bend_hi,a.bend_pos]

def draw (d s h : ℝ) (p b : V2) : Member → Set V2
  | .top => Contact.fixed d (s^2)
  | .low => mobile d (s^2) p
  | .upperKey => above d s 0
  | .lowerKey => below d s p
  | .first => Lock.Plate.placed 0 b h
  | .last => Lock.Plate.placed b p h

def left (A : Set V2) (r : ℝ) := ∀ z ∈ A, z.1 ≤ r
def right (A : Set V2) (r : ℝ) := ∀ z ∈ A, r ≤ z.1

theorem away {A B : Set V2} {a b : ℝ} (l : left A a) (r : right B b) (gt : a < b) :
    Disjoint (convexHull ℝ A) (convexHull ℝ B) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have le : dot2 E x ≤ a := UniversalWrite.hull_bound
    (fun z hz => by simpa [dot2,E] using l z hz) hx
  have ge : dot2 (-E) x ≤ -b := UniversalWrite.hull_bound
    (fun z hz => by simpa [dot2,E] using r z hz) hy
  simp [dot2,E] at le ge
  exact gt.not_ge (ge.trans le)

theorem lane (a : Range d (s^2)) (x : |p.1| ≤ s^2/100) (t : StrictTether d s h p b)
    (k : Member) :
    (k ≠ .upperKey → left (draw d s h p b k) 1) ∧
    (k ≠ .lowerKey → right (draw d s h p b k) (-1)) := by
  have f := abs_le.mp x
  cases k with
  | top | low =>
    constructor <;> rintro _ _ ⟨_,⟨i,rfl⟩,rfl⟩
    all_goals simp [Contact.centered,Lock.Plate.world,Lock.place,E,N]
    all_goals linarith only [abs_le.mp (tip_lane a i),a.top,f]
  | first =>
    constructor <;> intro _ z hz <;>
      linarith only [abs_le.mp (t.link_width.1 z hz),a.top]
  | last =>
    rw [draw,reverse_placed b p]
    constructor <;> intro _ z hz <;>
      linarith only [abs_le.mp (t.link_width.2 z hz),a.top]
  | upperKey =>
    refine ⟨fun e => (e rfl).elim,?_⟩
    rintro _ _ ⟨_,⟨i,rfl⟩,rfl⟩
    simp [hub]
    linarith only [abs_le.mp (leaf_box a i).1]
  | lowerKey =>
    refine ⟨?_,fun e => (e rfl).elim⟩
    rintro _ _ ⟨_,⟨i,rfl⟩,rfl⟩
    simp [hub]
    linarith only [abs_le.mp (leaf_box a i).1,a.top,f]

theorem upper_clear (a : Range d (s^2)) (x : |p.1| ≤ s^2/100) (t : StrictTether d s h p b)
    (k : Member) (ne : k ≠ .upperKey) :
    Disjoint (convexHull ℝ (draw d s h p b k)) (convexHull ℝ (draw d s h p b .upperKey)) := by
  apply away ((lane a x t k).1 ne) (b:=7) _ (by norm_num)
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  simp [hub]
  linarith only [abs_le.mp (leaf_box a i).1]

theorem lower_clear (a : Range d (s^2)) (x : |p.1| ≤ s^2/100) (t : StrictTether d s h p b)
    (k : Member) (ne : k ≠ .lowerKey) :
    Disjoint (convexHull ℝ (draw d s h p b .lowerKey)) (convexHull ℝ (draw d s h p b k)) := by
  apply away (a:= -7) _ ((lane a x t k).2 ne) (by norm_num)
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  simp [hub]
  linarith only [abs_le.mp (leaf_box a i).1,a.top,abs_le.mp x]

end VertexDecision.Universal.PhysicalHinge
