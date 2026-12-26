import VertexDecision.Aligned

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {own : Bool} {s q t α : ℝ} {x y : V2}

def Box (x : V2) := |x.1| ≤ 6 ∧ |x.2| ≤ 9
def Far (x : V2) := Box x ∧ 1/40 ≤ x.2
def AtRear (x : V2) := |x.1| ≤ 13/10 ∧ |x.2| ≤ 1/100

theorem AtRear.box (h : AtRear x) : Box x :=
  ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem Far.level (h : Far x) (hq : |q| ≤ 1/1000) (ha : α ≤ 0) :
    α + 1/100 ≤ Lock.level q x := by
  have e : |q*x.1| ≤ 1/1000 * 6 := by
    rw [abs_mul]
    exact mul_le_mul hq h.1.1 (abs_nonneg _) (by norm_num)
  unfold Lock.level
  linarith [h.2,(abs_le.mp e).1]

theorem Far.support (h : Far x) (pos : 0 < s) (sm : s ≤ 1/10000) : Supported s own x := by
  obtain ⟨d,_,g,u,_,e,_⟩ := grade_range pos sm
  have lim : (if own then eta s else 0) ≤ eta s := by split <;> linarith
  have sq : |s| ≤ 1/1000 := by rw [abs_of_pos pos]; linarith
  have gq : |grade s| ≤ 1/1000 := by rwa [abs_of_pos g]
  have ngq : |-grade s| ≤ 1/1000 := by rwa [abs_neg]
  exact ⟨by linarith [h.level sq (le_refl 0)],by linarith [h.level ngq (le_refl 0)],
    by linarith [h.level gq (le_refl 0)]⟩

private theorem pad {a b z : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (mz : z ≤ 1/100)
    (l : α ≤ a) (r : α ≤ b) (slack : α + 1/100 ≤ a ∨ α + 1/100 ≤ b) :
    α ≤ (1-t)*a + t*b - z*t*(1-t) := by
  have non : 0 ≤ 1-t := by linarith
  have bound := mul_le_mul_of_nonneg_right mz (mul_nonneg lo non)
  rcases slack with h|h
  · linarith only [bound,sq_nonneg (1-t),mul_le_mul_of_nonneg_left h non,
      mul_le_mul_of_nonneg_left r lo]
  · linarith only [bound,sq_nonneg t,mul_le_mul_of_nonneg_left h lo,
      mul_le_mul_of_nonneg_left l non]

private theorem bend_level (pos : 0 < s) (sm : s ≤ 1/10000)
    (bx : Box x) (by' : Box y) (far : Far x ∨ Far y)
    (lo : 0 ≤ t) (hi : t ≤ 1) (hq : |q| ≤ 1/1000) (ha : α ≤ 0)
    (l : α ≤ level q x) (r : α ≤ level q y) : α ≤ level q (bend s x y t) := by
  obtain ⟨d,ds,_,_,_,_,_⟩ := grade_range pos sm
  have dsq : (delta s)^2 ≤ 1/10000 := by nlinarith
  have z : |q*(y.2-x.2)| ≤ 1/1000*18 := by
    rw [abs_mul]
    have h : |y.2-x.2| ≤ 18 := by
      obtain ⟨a,b⟩ := abs_le.mp bx.2
      obtain ⟨e,f⟩ := abs_le.mp by'.2
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact mul_le_mul hq h (abs_nonneg _) (by norm_num)
  have top : level q (perp (y-x)) ≤ 13 := by
    simp only [level,perp,Prod.fst_sub,Prod.snd_sub]
    linarith [(abs_le.mp bx.1).1,(abs_le.mp by'.1).2,(abs_le.mp z).1]
  have bound : (delta s)^2 * level q (perp (y-x)) ≤ 1/100 := by
    linarith [mul_le_mul_of_nonneg_left top (sq_nonneg (delta s))]
  have eq : level q (bend s x y t) = (1-t)*level q x + t*level q y -
      ((delta s)^2 * level q (perp (y-x)))*t*(1-t) := by
    simp [level,bend,delta]
    ring
  rw [eq]
  apply pad lo hi bound l r
  exact far.imp (fun k => k.level hq ha) (fun k => k.level hq ha)

theorem bend_support (pos : 0 < s) (sm : s ≤ 1/10000)
    (bx : Box x) (by' : Box y) (far : Far x ∨ Far y)
    (l : Supported s own x) (r : Supported s own y)
    (lo : 0 ≤ t) (hi : t ≤ 1) : Supported s own (bend s x y t) := by
  obtain ⟨d,_,g,u,_,e,_⟩ := grade_range pos sm
  have lim : (if own then eta s else 0) ≤ eta s := by split <;> linarith
  have sq : |s| ≤ 1/1000 := by rw [abs_of_pos pos]; linarith
  have gq : |grade s| ≤ 1/1000 := by rwa [abs_of_pos g]
  have ngq : |-grade s| ≤ 1/1000 := by rwa [abs_neg]
  exact ⟨bend_level pos sm bx by' far lo hi sq le_rfl l.1 r.1,
    bend_level pos sm bx by' far lo hi ngq (by linarith) l.2.1 r.2.1,
    bend_level pos sm bx by' far lo hi gq (by linarith) l.2.2 r.2.2⟩

theorem Far.bend (a : Far x) (b : Far y) (pos : 0 < s) (sm : s ≤ 1/10000)
    (lo : 0 ≤ t) (hi : t ≤ 1) : Supported s own (Plate.bend s x y t) :=
  bend_support pos sm a.1 b.1 (.inl a) (a.support pos sm) (b.support pos sm) lo hi

theorem rear_support (pos : 0 < s) (sm : s ≤ 1/10000) (a : Label) (hx : x ∈ rear s a) :
    AtRear x ∧ Supported s a.owns x := by
  obtain ⟨d,ds,_,_,h,e,eq⟩ := grade_range pos sm
  have p : 0 < tau s := by unfold tau; positivity
  have k : tau s ≤ 1/100 := by unfold tau; nlinarith
  have l : 0 < tau s*s := mul_pos p pos
  have m := mul_le_mul_of_nonneg_left k pos.le
  have lim : (if a.owns then eta s else 0) ≤ eta s := by split <;> linarith
  have data : x = 0 ∨ x = long s ∨ (x = untagged s ∧ a.owns = false) ∨ x = short s ∨
      x = longBack s ∨ x = shortBack s := by
    cases a <;> simp [rear,Label.owns] at hx ⊢ <;> tauto
  rcases data with rfl|rfl|⟨rfl,ko⟩|rfl|rfl|rfl <;>
    simp only [AtRear,Supported,level,grade,short,shortBack,long,longBack,untagged,
      Prod.fst_zero,Prod.snd_zero,abs_le] <;>
    (try simp only [ko,Bool.false_eq_true,ite_false]) <;>
    refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_,?_,?_⟩ <;> linarith

end VertexDecision.Lock.Plate
