import VertexDecision.PlateSurface

noncomputable section
namespace VertexDecision.StrictTree
open Flare Filter _root_.Topology

namespace TurnAt

def radius (a b : ℝ) := Real.sqrt (a^2+b^2)

def turn (a b : ℝ) (q x : V2) : V2 :=
  (q.1+(a*(x.1-q.1)-b*(x.2-q.2))/radius a b,
   q.2+(a*(x.2-q.2)+b*(x.1-q.1))/radius a b)

theorem positive {a : ℝ} (b : ℝ) (ha : 0 < a) : 0 < radius a b :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg b))

theorem rigid {a : ℝ} (b : ℝ) (ha : 0 < a) (q x y : V2) :
    sq2 (turn a b q x - turn a b q y) = sq2 (x-y) := by
  have r := (positive b ha).ne'
  have id : radius a b ^ 2 = a^2+b^2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
  simp only [turn,sq2,dot2,Prod.fst_sub,Prod.snd_sub]
  field_simp
  linear_combination -((x.1-y.1)^2+(x.2-y.2)^2) * id

theorem identity {a : ℝ} (ha : 0 < a) (q x : V2) : turn a 0 q x = x := by
  have d : radius a 0 = a := by simp [radius,Real.sqrt_sq ha.le]
  apply Prod.ext <;> simp only [turn,d] <;> field_simp <;> ring

theorem at_point (a b : ℝ) (q : V2) : turn a b q q = q := by
  apply Prod.ext <;> simp [turn]

def first (n w : V2) (t : ℝ) := sq2 n + t * dot2 n w
def second (n w : V2) (t : ℝ) := t * (n.2*w.1-n.1*w.2)

theorem first_pos {n : V2} (w : V2) (h : 0 < sq2 n) : 0 < first n w 0 := by
  simpa [first] using h

theorem continuous {n : V2} (w q x : V2) (h : 0 < sq2 n) :
    ContinuousAt (fun t => turn (first n w t) (second n w t) q x) 0 := by
  have a := (positive (second n w 0) (first_pos w h)).ne'
  unfold radius first second at a
  unfold turn radius first second
  fun_prop (disch := exact a)

theorem outward {n w q x : V2} {t : ℝ} (h : 0 < sq2 n) (pos : 0 < t)
    (a : 0 < first n w t) (left : dot2 n q ≤ dot2 n x) (right : dot2 w q < dot2 w x) :
    dot2 n q < dot2 n (turn (first n w t) (second n w t) q x) := by
  have r := positive (second n w t) a
  have id : (dot2 n (turn (first n w t) (second n w t) q x)-dot2 n q) *
        radius (first n w t) (second n w t) =
      sq2 n * ((dot2 n x-dot2 n q) + t*(dot2 w x-dot2 w q)) := by
    simp only [turn,dot2]
    field_simp
    simp only [first,second,sq2,dot2]
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ r.le
  rw [id]
  exact mul_pos h (add_pos_of_nonneg_of_pos (sub_nonneg.mpr left)
    (mul_pos pos (sub_pos.mpr right)))

theorem point_gap {n q : V2} {S T : Set V2}
    (l : ∀ x ∈ S, dot2 n x ≤ dot2 n q) (r : ∀ x ∈ T, dot2 n q < dot2 n x) :
    convexHull ℝ (insert q S) ∩ convexHull ℝ (insert q T) = {q} := by
  let H := {x : V2 | x = q ∨ dot2 n q < dot2 n x}
  have con : Convex ℝ H := by
    intro x hx y hy a b ha hb tot
    rcases ha.eq_or_lt with e|pa
    · rw [← e,zero_add] at tot
      simpa [← e,tot] using hy
    rcases hb.eq_or_lt with e|pb
    · rw [← e,add_zero] at tot
      simpa [← e,tot] using hx
    have add : dot2 n (a • x + b • y) - dot2 n q =
        a*(dot2 n x-dot2 n q) + b*(dot2 n y-dot2 n q) := by
      simp only [dot2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      linear_combination (n.1*q.1+n.2*q.2) * tot
    rcases hx with eq|sx <;> rcases hy with h|sy
    · left
      rw [eq,h,← add_smul,tot,one_smul]
    · right
      apply sub_pos.mp
      rw [add,eq,sub_self,mul_zero,zero_add]
      exact mul_pos pb (sub_pos.mpr sy)
    · right
      apply sub_pos.mp
      rw [add,h,sub_self,mul_zero,add_zero]
      exact mul_pos pa (sub_pos.mpr sx)
    · right
      apply sub_pos.mp
      rw [add]
      exact add_pos (mul_pos pa (sub_pos.mpr sx)) (mul_pos pb (sub_pos.mpr sy))
  have lin : IsLinearMap ℝ (dot2 n) := by
    constructor <;> intros <;> simp [dot2] <;> ring
  have cover : convexHull ℝ (insert q T) ⊆ H := by
    apply convexHull_min _ con
    rintro x (e|s)
    · exact Or.inl e
    exact Or.inr (r _ s)
  have bound : convexHull ℝ (insert q S) ⊆ {x | dot2 n x ≤ dot2 n q} := by
    apply convexHull_min _ (convex_halfSpace_le lin _)
    rintro x (e|s)
    · exact le_of_eq (congrArg (dot2 n) e)
    exact l _ s
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨subset_convexHull ℝ _ (Set.mem_insert _ _),subset_convexHull ℝ _ (Set.mem_insert _ _)⟩)
  rintro x ⟨a,b⟩
  exact (show x = q ∨ dot2 n q < dot2 n x from cover b).resolve_right (not_lt.mpr (bound a))

end TurnAt

open TurnAt

theorem open_hinge {A B : Set V2} {q : V2} (fin : B.Finite) (_ne : B.Nonempty)
    (extreme : q ∉ convexHull ℝ B) (apart : Halfplanes (insert q A) (insert q B)) :
    ∃ f : ℝ → V2 → V2, (∀ x, ContinuousAt (fun t => f t x) 0) ∧
      (∀ x, f 0 x = x) ∧ (∀ t, f t q = q) ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
        (∀ x y, sq2 (f t x - f t y) = sq2 (x-y)) ∧
        convexHull ℝ (insert q A) ∩ convexHull ℝ (f t '' (insert q B)) = {q} := by
  obtain ⟨n,r,nz,l,k⟩ := apart
  have eq : dot2 n q = r := le_antisymm (l _ (Set.mem_insert _ _)) (k _ (Set.mem_insert _ _))
  have sep : Gap {q} B := by
    rw [gap_iff (Set.finite_singleton _) fin,convexHull_singleton,Set.disjoint_singleton_left]
    exact extreme
  obtain ⟨w,a,b,c⟩ := sep
  have norm : 0 < sq2 n := by
    by_contra! d
    simp only [sq2,dot2] at d
    exact nz (Prod.ext (by change n.1 = 0; nlinarith [sq_nonneg n.2])
      (by change n.2 = 0; nlinarith [sq_nonneg n.1]))
  refine ⟨fun t => turn (first n w t) (second n w t) q,
    fun x => TurnAt.continuous _ _ _ norm,?_,fun t => at_point _ _ _,?_⟩
  · intro x
    dsimp only
    rw [show second n w 0 = 0 by simp [second]]
    exact identity (first_pos w norm) q x
  have cont : ContinuousAt (first n w) 0 := by unfold first; fun_prop
  have g : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < first n w t :=
    (cont.eventually (lt_mem_nhds (first_pos w norm))).filter_mono nhdsWithin_le_nhds
  filter_upwards [g,self_mem_nhdsWithin] with t ht pos
  refine ⟨rigid _ ht _,?_⟩
  rw [Set.image_insert_eq,at_point]
  apply point_gap (n:=n)
  · exact fun x m => (l x (Set.mem_insert_of_mem q m)).trans_eq eq.symm
  rintro _ ⟨x,m,rfl⟩
  exact outward norm pos ht (eq.trans_le (k x (Set.mem_insert_of_mem q m)))
    ((b _ (Set.mem_singleton _)).trans (c _ m))

end VertexDecision.StrictTree
