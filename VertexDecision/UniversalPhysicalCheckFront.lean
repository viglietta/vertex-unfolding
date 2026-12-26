import VertexDecision.UniversalPhysicalCheckScore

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

theorem lip (a : Range d δ) (ax : Slide.Axes v w) (f : |k| ≤ 2*δ^2)
    {y : ℝ} (byy : |y| ≤ 1/10) (p : V2) :
    p+y • (v+j • w) ∈ convexHull ℝ (compareAt d δ j k p v w) := by
  obtain ⟨l,r,_⟩ := compare_pts a j f ax p
  obtain ⟨y₁,y₂⟩ := abs_le.mp byy
  convert convex_convexHull ℝ _ l r (show 0 ≤ 1/2-5*y by linarith)
    (show 0 ≤ 1/2+5*y by linarith) (by ring) using 1
  ext <;> simp <;> ring

theorem coincident (ax : Slide.Axes v w) (e : dot2 (w-j • v) (q-p) = 0) :
    q-p = dot2 v (q-p) • (v+j • w) := by
  have f : dot2 w (q-p) = j*dot2 v (q-p) := by
    simp [dot2] at e ⊢
    linarith only [e]
  have g := Lock.expand ax (q-p)
  simp only [f,Lock.place,mul_comm j,mul_smul,← smul_add] at g
  exact g.symm

def common (p v w : V2) (j : ℝ) : Set V2 :=
  {x | ∃ y : ℝ, |y| ≤ 3/50 ∧ x = p+y • (v+j • w)}

theorem overlap (a : Range d δ) (ax : Slide.Axes v w) (f : |k| ≤ 2*δ^2)
    (small : |dot2 v (q-p)| ≤ 1/25) (e : dot2 (w-j • v) (q-p) = 0) :
    common p v w j ⊆ convexHull ℝ (compareAt d δ j 0 p v w) ∩
      convexHull ℝ (compareAt d δ j k q (-v) (-w)) := by
  rintro _ ⟨y,h,rfl⟩
  refine ⟨lip a ax (by simp; positivity) (h.trans (by norm_num)) _,?_⟩
  have u : |dot2 v (q-p)-y| ≤ 1/10 :=
    (abs_sub _ _).trans ((add_le_add small h).trans (by norm_num))
  have v' := lip (j:=j) a (Lock.Plate.axes_neg ax) f u q
  rw [smul_neg,← neg_add,smul_neg,sub_smul,← coincident ax e] at v'
  convert v' using 1
  abel

theorem small_component {l r : V2} (ax : Slide.Axes v w)
    (left : Slide.Near (1/100) l) (right : Slide.Near (1/100) r) :
    |dot2 v ((p-k • w+r)-(p+l))| ≤ 1/25 := by
  have h := ax.perp
  have e : dot2 v ((p-k • w+r)-(p+l)) = dot2 v (r-l) := by
    simp [dot2] at h ⊢
    linear_combination -k*h
  have c := unit_component ax.first
  rw [e,dot2]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,Prod.fst_sub,Prod.snd_sub]
  exact (add_le_add
    (mul_le_mul c.1 ((abs_sub _ _).trans (add_le_add right.1 left.1)) (abs_nonneg _) zero_le_one)
    (mul_le_mul c.2 ((abs_sub _ _).trans (add_le_add right.2 left.2)) (abs_nonneg _)
      zero_le_one)).trans (by norm_num)

end VertexDecision.Universal.PhysicalCheck
