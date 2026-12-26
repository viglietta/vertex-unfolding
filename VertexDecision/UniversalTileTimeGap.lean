import VertexDecision.UniversalBoughPlan
import VertexDecision.UniversalRegularFork

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open scoped Classical

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q}

abbrev Flags := Fin 4 → Bool

def present (h : 0 < u) (v : Distance.Block Q) : Flags := fun i => decide (reaches h v i)

def missing (p : Flags) : Fin 4 :=
  if !p 0 then 0 else if !p 1 then 1 else if !p 2 then 2 else 3

theorem only {p : Flags} {j : Fin 4} (a : p j = false)
    (b : ¬ ∃ i k, ∀ t, p t = true → t = i ∨ t = k) : missing p = j := by
  have k : p (missing p) = false := by
    unfold missing
    split
    · simpa using ‹(!p 0) = true›
    split
    · simpa using ‹(!p 1) = true›
    split
    · simpa using ‹(!p 2) = true›
    fin_cases j <;> simp_all
  by_contra c
  have rest : ∀ i j : Fin 4, i ≠ j → ∃ x y, ∀ z, z ≠ i → z ≠ j → z = x ∨ z = y := by decide
  obtain ⟨x,y,d⟩ := rest _ _ c
  apply b
  refine ⟨x,y,fun z f => d z ?_ ?_⟩ <;> intro e <;> subst z <;> simp_all

theorem gap {j : Fin 4} (a : realPt (Bough.vacant h v - Block.cell v) = Regular.axis j) :
    present h v j = false := by
  apply decide_eq_false
  rintro ⟨⟨e,f⟩,b,d⟩
  change Block.cell v = socket e f at b
  change realPt (other e f - socket e f) = Regular.axis j at d
  rw [← b] at d
  have l := d.trans a.symm
  have k : other e f - Block.cell v = Bough.vacant h v - Block.cell v :=
    Prod.ext (Int.cast_injective (α:=ℝ) (congrArg Prod.fst l))
      (Int.cast_injective (α:=ℝ) (congrArg Prod.snd l))
  have r := (Bough.used b).2
  rw [sub_left_inj.mp k] at r
  exact (Bough.gap h v).choose_spec.2 r

def stem (p : Flags) : Fin 4 := missing p + 2

theorem vacancy (t : ¬ simple h v) :
    realPt (Bough.vacant h v - Block.cell v) = Regular.axis (missing (present h v)) := by
  obtain ⟨j,a⟩ := Regular.direction (show step (Block.cell v) (Bough.vacant h v)
    from (Bough.gap h v).choose_spec.1)
  have k : missing (present h v) = j := only (gap a) (by simpa [present,simple] using t)
  rw [k,a]

theorem pose (t : ¬ simple h v) :
    Bough.pose h v = Regular.pose (stem (present h v)) false := by
  have q (i : Fin 4) : Regular.axis (i+2) = -Regular.axis i := by
    fin_cases i <;> ext <;> simp [Regular.axis,Regular.spin,Regular.turn]
  unfold Bough.pose
  apply Regular.swing _ false false
  rw [stem,q,← vacancy t]
  ext <;> simp [hand,shaft,Bough.stem,realPt] <;> ring

end VertexDecision.Universal.TileTime
