import VertexDecision.UniversalOpenJoint
import VertexDecision.UniversalReadBuild
import VertexDecision.TenForkTurns

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology
open Narrow (signX)

variable {r L : ℝ} {m i k : ℕ} {j : Bool} {a : ℕ → Turn} {f : ℝ → ℕ → Turn}

def fork (L : ℝ) : Set V2 := Set.range (fun i => L • Fork.tile L i)

theorem fork_nonneg (big : 40000 ≤ L) (i n : Fin 10) :
    0 ≤ Fork.score (1/L) i (Fork.tile L n) := by
  have h := Fork.scaled (show 10000 ≤ L by linarith)
  by_cases a : i = n
  · subst n
    exact (Fork.tight h i).1.ge
  by_cases b : i+1 = n
  · subst n
    exact (Fork.tight h i).2.ge
  exact (Fork.support h i n a b).le

theorem fork_roof (big : 40000 ≤ L) : Roof L (fork L) := by
  have p : 0 < L := by linarith
  refine ⟨⟨2,?_⟩,?_,?_⟩
  · ext <;> simp [Fork.tile,Fork.vertex]
  · rintro _ ⟨i,rfl⟩
    have a := fork_nonneg big 1 i
    have b := fork_nonneg big 2 i
    norm_num [Fork.score,Fork.plane,dot2] at a b
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos p]
    rw [mul_left_comm, mul_le_mul_iff_right₀ p,div_eq_mul_inv _ L]
    rcases le_total 0 (Fork.tile L i).1 with e|e
    · rw [abs_of_nonneg e]
      linarith only [b]
    rw [abs_of_nonpos e]
    linarith only [a]
  rintro _ ⟨i,rfl⟩
  have c := fork_nonneg big 0 i
  norm_num [Fork.score,Fork.plane,dot2] at c
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [mul_left_comm,← mul_add]
  rw [← div_le_iff₀' p,div_eq_mul_inv _ L,div_eq_mul_inv _ L]
  linarith only [c]

theorem line_segment {S : Set V2} (cv : Convex ℝ S) {z a b : V2} {u v : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (x : a.1 < z.1) (y : z.1 < b.1)
    (pa : u*a.1+a.2=v) (pb : u*b.1+b.2=v) (pz : u*z.1+z.2=v) : z ∈ S := by
  have p := sub_pos.mpr (x.trans y)
  have e := cv ha hb (div_pos (sub_pos.mpr y) p).le (div_pos (sub_pos.mpr x) p).le
    (by field_simp; ring)
  convert e using 1
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp
  · ring
  linear_combination (b.1-a.1)*pz - (b.1-z.1)*pa - (z.1-a.1)*pb

theorem fork_receiver (big : 40000 ≤ L) : World.Receiver (convexHull ℝ (fork L)) L := by
  have p : 0 < L := by linarith
  have cv := convex_convexHull ℝ (fork L)
  have h (n : Fin 10) : L • Fork.tile L n ∈ convexHull ℝ (fork L) :=
    subset_convexHull ℝ _ (Set.mem_range_self n)
  have b := Fork.scaled (show 10000 ≤ L by linarith)
  have knee : ((-3/2*L,33/40):V2) ∈ convexHull ℝ (fork L) := by
    convert h 1 using 1
    ext <;> norm_num [Fork.tile,Fork.vertex] <;> field_simp
  have root : (0:V2) ∈ convexHull ℝ (fork L) := subset_convexHull _ _ (fork_roof big).atPin
  refine ⟨?_,knee,root,?_,?_⟩
  · apply line_segment cv (u:=17/20/L) (v:=-(9/20)) (h 0) knee
    · change L*(-35/4+Fork.U (1/L)) < -3*L
      linarith only [p,mul_lt_mul_of_pos_left (show Fork.U (1/L) < 1 by linarith only [b.uh,b.hi]) p]
    · change -3*L < -3/2*L
      linarith only [p]
    · have w := b.left
      change 17/20/L * (L * (-35/4+Fork.U (1/L))) + L * Fork.U (1/L) = _
      field_simp at w ⊢
      linarith only [w]
    · norm_num; field_simp; ring
    norm_num; field_simp; ring
  · apply line_segment cv (u:=-(11/20/L)) (v:=0) root (h 3)
    · change 0 < 3*L
      positivity
    · change 3*L < L*(35/4-Fork.V (1/L))
      linarith only [p,mul_lt_mul_of_pos_left (show Fork.V (1/L) < 1 by linarith only [b.vh,b.hi]) p]
    · simp
    · have w := b.bottom
      change -(11/20/L) * (L * (35/4-Fork.V (1/L))) + L * Fork.Z (1/L) = _
      field_simp at w ⊢
      linarith only [w]
    norm_num; field_simp; ring
  apply Shape.triangle cv root (h 5) (h 8) <;>
    norm_num [Fork.tile,Fork.vertex,Plane.det] <;> nlinarith only [sq_pos_of_pos p]

theorem fork_joint (m : ℕ) (big : 40000 ≤ L) {ε : ℝ} (e : 0 < ε) :
    World.Receiver (convexHull ℝ (fork L)) L ∧
    ∃ a δ, Ready m L ε a ∧ Allowed m L a δ ∧ 0 < δ ∧
      ∀ t : Bool → Turn, (∀ d, Retreat.near δ (t d)) → Strict m L a (fun _ => fork L) t := by
  obtain ⟨a,δ,h,u,p,v⟩ := four_rows m big e
  exact ⟨fork_receiver big,a,δ,h,u,p,fun t => v _ t (fun _ => fork_roof big)⟩

end VertexDecision.Ten.Opening
