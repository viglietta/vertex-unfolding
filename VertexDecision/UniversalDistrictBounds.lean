import VertexDecision.UniversalDistrictFrame

noncomputable section
namespace VertexDecision.Universal.District
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate Member LeadsOf Address Parts endpiece)
open Distance (Routed Box Bounded near_iff)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End (Range)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (rate u)} {M : Sheet u h Q → Motion} {L : ℚ}
    {z : Slot} {i : Fin 8} {t : Build.Test} {k : Lattice.Parts Q}
    {A B : Set V2} {p x y c l r : V2} {b up key : Bool}
    {s d δ : ℝ} {S : LeadsOf u h Q}

open Ten.End (comparisonPlate)
open PhysicalCheck (panel jack height face marks)
open PhysicalHinge (shift_view)
variable {f : z.used (n+3*m)} {e : Build.code Q z i = some (.check t)}
    {large : 10^9 ≤ u} {big : 40000 ≤ L}

open Ten.End

theorem rectangle {j k : ℝ} (a : Range d δ) (g : |j| ≤ 1) (l : |k| ≤ 2*δ^2)
    (p : x ∈ Set.range (comparisonPlate d δ j k)) :
    |x.1| ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 4 := by
  obtain ⟨w,rfl⟩ := p
  have m : |k| ≤ 1/1000 := l.trans (by nlinarith only [a.low,a.top])
  have q := abs_le.mp g
  have r := abs_le.mp m
  have hj := mul_le_mul_of_nonneg_left q.2 a.bend_pos.le
  have ij := mul_le_mul_of_nonneg_left q.1 a.bend_pos.le
  have hk := mul_le_mul_of_nonneg_left r.2 a.bend_pos.le
  have ik := mul_le_mul_of_nonneg_left r.1 a.bend_pos.le
  have w₁ := mul_nonneg a.pos.le a.bend_pos.le
  have w₂ := mul_le_mul_of_nonneg_left a.small a.bend_pos.le
  fin_cases w <;>
    norm_num [comparisonPlate,Ten.End.shape,Ten.End.expand,comparison,flat,Ten.End.frac,bend,
      Fin.reduceAdd,Fin.reduceFinMk,abs_le] <;>
    repeat' first | apply And.intro | linarith only [a.bend_pos,a.bend_hi,a.small,a.pos,q,r,hj,ij,hk,ik,w₁,w₂]

theorem projection {n : V2} (a : sq2 n = 1) {m : ℝ} (e : Slide.Near m x) :
    |dot2 n x| ≤ 2*m := by
  obtain ⟨u,v⟩ := unit_component a
  unfold dot2
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul u e.1 (abs_nonneg _) zero_le_one)
    (mul_le_mul v e.2 (abs_nonneg _) zero_le_one)).trans (by linarith)

theorem box_embed (T : Pose) (p : V2) (a : |x.1| ≤ 1) (l : 0 ≤ x.2) (g : x.2 ≤ 4) :
    dist (embed T p 1 x) p ≤ 5 := by
  obtain ⟨i,j⟩ := unit_component T.axes.first
  obtain ⟨k,m⟩ := unit_component T.axes.second
  have b : |x.2| ≤ 4 := by rwa [abs_of_nonneg l]
  have c (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |x.1*u+x.2*v| ≤ 5 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul a hu (abs_nonneg _) zero_le_one)
      (mul_le_mul b hv (abs_nonneg _) (by norm_num))).trans (by norm_num)
  rw [← near_iff,embed,one_smul,add_sub_cancel_left]
  exact ⟨c _ _ i k,c _ _ j m⟩

theorem check_box (a : Range d (rate u^2)) (z : Slot) (i : Fin 8) (t : Build.Test) (b : Bool) :
    Box (focus z i) 8 (marks d u z i t b) := by
  rw [PhysicalCheck.shape]
  have w := unit_component (Ten.Contact.panel_axes z i).second
  have c : dist (jack z i b) (focus z i) ≤ 3 := by
    rw [← near_iff]
    cases b <;> simp [jack,Slide.Near,abs_le,-abs_mul] at w ⊢ <;>
      repeat' first | apply And.intro | linarith only [w]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨l,r,b⟩ := rectangle a (Lattice.incline_bound _ _) (PhysicalCheck.height_ok _ _ _) hx
  exact (dist_triangle _ _ _).trans ((add_le_add (box_embed _ _ l r b) c).trans (by norm_num))

end VertexDecision.Universal.District
