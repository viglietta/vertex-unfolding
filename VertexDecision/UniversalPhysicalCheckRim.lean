import VertexDecision.UniversalPhysicalHinge
import VertexDecision.UniversalSupplyGap

noncomputable section
namespace VertexDecision.Universal.PhysicalCheck
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit)
open Ten Ten.Contact Ten.End
open Ten.World (Pose)
open PhysicalHinge (cycle occurs ten shift shift_view Direct shift_direct)
open UniversalWrite (Spread)

variable {d δ s j k ε : ℝ} {p q v w : V2} {u : ℤ} {z : Slot} {i : Fin 8}
    {t : Build.Test} {m n : ℕ} {Q : Fin m → Equation (Fin n)}

def orient (v w : V2) (i : Fin 10) := if 0 < Plane.det v w then i else Fin.rev i

theorem reverse (i : Fin 10) : Fin.rev (i+1)+1 = Fin.rev i := by
  fin_cases i <;> decide

theorem area (p v w : V2) (a : ℝ) (x y z : V2) :
    Plane.det (Contact.centered p v w a y - Contact.centered p v w a x)
      (Contact.centered p v w a z - Contact.centered p v w a x) =
    Plane.det v w * Plane.det (y-x) (z-x) := by
  simp [Contact.centered,Lock.Plate.world,Lock.place,Plane.det]
  ring

def frame (p v w : V2) (a : ℝ) (f : Fin 10 → V2) (i : Fin 10) :=
  Contact.centered p v w a (f (orient v w i))

theorem framed_range (p v w : V2) (a : ℝ) (f : Fin 10 → V2) :
    Set.range (frame p v w a f) = Contact.centered p v w a '' Set.range f := by
  apply Set.Subset.antisymm
  · rintro _ ⟨j,rfl⟩
    exact ⟨_,Set.mem_range_self _,rfl⟩
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  exact ⟨orient v w j,by unfold frame orient; split <;> simp⟩

theorem framed_strict (p : V2) (ax : Slide.Axes v w) (a : ℝ) {f : Fin 10 → V2}
    (g : End.Strict f) : End.Strict (frame p v w a f) := by
  have c : CCW (frame p v w a f) := by
    intro i j x y
    simp only [frame,area,orient]
    split
    · next h => exact mul_pos h (g.turns i j x y)
    next h =>
      have t := lt_of_le_of_ne (le_of_not_gt h) (Lock.Plate.gram_det ax)
      apply mul_pos_of_neg_of_neg t
      have v : Fin.rev (i+1)+1 ≠ Fin.rev j := by
        rw [reverse]
        exact Fin.rev_injective.ne x
      have f := g.turns (Fin.rev (i+1)) (Fin.rev j) (Fin.rev_injective.ne y) v
      rw [reverse] at f
      simp only [Plane.det,Prod.fst_sub,Prod.snd_sub] at f ⊢
      linarith only [f]
  refine ⟨c,?_,by decide⟩
  rw [Set.ncard_range_of_injective (c.distinct (by decide))]
  simp

def outline (d δ j k : ℝ) (p v w : V2) :=
  cycle (frame p v w (23/8+k) (comparisonPlate d δ j k))

theorem corners (d δ j k : ℝ) (p v w : V2) :
    Lock.Plate.corners (outline d δ j k p v w) = compareAt d δ j k p v w := by
  rw [outline,occurs,framed_range]
  rfl

theorem perimeter (r : Range d δ) (e : |j| ≤ 1) (g : |k| ≤ 2*δ^2)
    (p : V2) (ax : Slide.Axes v w) :
    Lock.Plate.Perimeter (outline d δ j k p v w) :=
  ten (framed_strict p ax _ (comparison_certified r e g).strict)

end VertexDecision.Universal.PhysicalCheck
