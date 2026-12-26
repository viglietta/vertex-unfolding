import VertexDecision.UniversalSweepRailFit
import VertexDecision.TenShapeAxis
import VertexDecision.UniversalRunRim
import VertexDecision.ExactPoints

noncomputable section
namespace VertexDecision.Universal.Stock.RowAxis
open Flare Tilt Ten Fabric
open Trace.Build (follow)
open Lock.Plate (Trail Perimeter)
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

def width (L : ℝ) := factor L * (237/100)

def order (u x y : V2) := |dot2 u x-dot2 u y| < 237/100

def Good (L : ℚ) (xs : List V2) (q u : V2) :=
  PatternFit xs (factor L ^ 2) (width L) (fun _ => width L) (Lens.applyTo (factor L • u)) ∧
  ∀ x ∈ Lock.Plate.corners xs, x ≠ q →
    (real2 (Lens.applyTo (factor L • u) q)).1 < (real2 (Lens.applyTo (factor L • u) x)).1

variable {u x y : V2} {L : ℚ} {n : ℕ}

theorem order.flip (a : order u x y) : order u y x := by
  rwa [order,abs_sub_comm]

theorem shown (f : Fin n → V2) :
    Lock.Plate.corners (reverseList f) = Set.range f := by
  ext z
  change z ∈ reverseList f ↔ _
  simp [reverseList]

theorem shrink (r : ℝ) (u x : V2) : dot2 (r • u) x = r * dot2 u x := by
  simp [dot2,mul_add,mul_assoc]

theorem fits (big : 40000 ≤ L) (f : Fin n → V2) (p e : Fin n) (u : V2)
    (hu : rational2 u) (one : sq2 u = 1)
    (a : Perimeter (reverseList f)) (head : (reverseList f).head? = some (f e))
    (b : ∀ x ∈ Lock.Plate.corners (reverseList f), rational2 x)
    (c : ExceedsWidth (Set.range f) (237/100))
    (d : ∀ i, i ≠ p → dot2 u (f p) < dot2 u (f i))
    (g : Trail (order u) (reverseList f) (f e)) :
    Good L (reverseList f) (f p) u := by
  have pos := factor_pos (L:=(L:ℝ)) (by exact_mod_cast big)
  have h : ScalarQ (L:ℝ) := ⟨L,rfl⟩
  have t : rational2 (factor L • u) := rational2.smul (by unfold factor; scalar_closure) hu
  constructor
  · apply Lens.Fits.fit _ b
    refine ⟨t,?_,by positivity,⟨237/100,by norm_num,by rwa [shown],by rw [width,mul_pow]⟩,
      by unfold width; positivity,?_⟩
    · rw [sq2,shrink]
      have eq : dot2 u (factor L • u) = factor L * sq2 u := by
        simp only [sq2,dot2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
        ring
      rw [eq,one,mul_one,sq]
    intro x hx y hy s
    have k := follow a head g hx hy s
    rw [min_self,shrink,shrink,← mul_sub,abs_mul,abs_of_pos pos]
    exact mul_lt_mul_of_pos_left k pos
  intro x hx ne
  have hn : f p ∈ Lock.Plate.corners (reverseList f) := by rw [shown]; exact ⟨_,rfl⟩
  rw [Lens.applyTo,Lens.applyTo,Lens.convert (Lens.exact_lens t (b _ hn)),
    Lens.convert (Lens.exact_lens t (b _ hx)),lens,lens,shrink,shrink]
  rw [shown] at hx
  obtain ⟨i,rfl⟩ := hx
  exact mul_lt_mul_of_pos_left (d i (fun h => ne (congrArg f h))) pos

end VertexDecision.Universal.Stock.RowAxis
