import VertexDecision.Tag

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

def next (h : ℝ) (x y : V2) := (1/2:ℝ) • (x+y) - (h/4) • perp (y-x)

def lower (k : ℝ) : V2 := (1/2,-k)
def upper (k : ℝ) : V2 := (1/2,k)
def thin : ℝ := 1/10^12

def link (h : ℝ) : List V2 :=
  let a := lower (1/5)
  let b := upper (1/5)
  [next h 0 a,a,next h a E,E,next h E b,b,next h b 0]

def bar (h : ℝ) : List V2 :=
  let a := lower thin
  let b := upper thin
  [a,next h a E,E,b,next h b 0]

def outline (xs : List V2) := corners (0 :: xs)

theorem cons_all (p : V2) (xs : List V2) (f : V2 → Prop) :
    (∀ z ∈ corners (p :: xs), f z) ↔ f p ∧ ∀ z ∈ corners xs, f z := by
  simp [corners]

theorem nil_all (f : V2 → Prop) : (∀ z ∈ corners [], f z) ↔ True := by simp [corners]

variable {h e k w : ℝ} {A : Set V2}

theorem diamond_width
    (o : 0 ∈ A) (a : lower k ∈ A) (x : E ∈ A) (b : upper k ∈ A)
    (pos : 0 < k) (bound : w^2+(w/(2*k))^2 < 1) : ExceedsWidth A w := by
  apply test_width
  intro v unit bad
  have p := bad _ x _ o
  have q := bad _ b _ a
  have h : |v.1| ≤ w := by simpa [E,dot2] using p
  have t : |v.2| ≤ w/(2*k) := by
    have e : dot2 v (upper k - lower k) = v.2 * (2*k) := by simp only [dot2,upper,lower,Prod.fst_sub,Prod.snd_sub]; ring
    rw [e,abs_mul,abs_of_pos (by positivity : 0 < 2*k)] at q
    exact (le_div_iff₀ (by positivity)).mpr q
  have m := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have n := sq_le_sq' (abs_le.mp t).1 (abs_le.mp t).2
  unfold sq2 dot2 at unit
  linarith

theorem link_width (h : ℝ) : ExceedsWidth (outline (link h)) (9/25) := by
  apply diamond_width (k := 1/5) <;> norm_num [outline,corners,link]

theorem bar_width (h : ℝ) : ExceedsWidth (outline (bar h)) (19*thin/10) := by
  apply diamond_width (k := thin) <;> norm_num [outline,corners,bar,thin]

set_option maxHeartbeats 1500000 in
theorem link_strict_short (pos : 0 < h) (sm : h ≤ 1/10000) :
    Around (GoodSide (outline (link h)) (27/100)) 0 (link h) := by
  have hh : h^2 ≤ h := by nlinarith
  have nz : 0 ≤ h^2 := sq_nonneg h
  simp only [Around,Along,link,List.cons_append,List.nil_append,and_true,true_or,or_true,true_and,
    GoodSide,StrictSide,outline,cons_all,nil_all]
  repeat' apply And.intro
  all_goals
    first
    | (right; right)
      simp only [det,next,lower,upper,E,perp,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,
        Prod.snd_zero,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      linarith
    | simp only [sq2,dot2,next,lower,upper,E,perp,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,
        Prod.snd_zero,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      linarith

set_option maxHeartbeats 1000000 in
theorem bar_strict (pos : 0 < h) (sm : h ≤ 1/10^16) :
    Around (StrictSide (outline (bar h))) 0 (bar h) := by
  have hh : h^2 ≤ h := by nlinarith
  have nz : 0 ≤ h^2 := sq_nonneg h
  simp only [Around,Along,bar,List.cons_append,List.nil_append,and_true,true_or,or_true,true_and,
    StrictSide,outline,cons_all,nil_all]
  repeat' apply And.intro
  all_goals
    right
    right
    simp only [det,next,lower,upper,E,perp,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,
      Prod.snd_zero,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,thin]
    linarith

theorem bar_projection (pos : 0 < h) (sm : h ≤ 1/10^16)
    (lo : 31*thin/10 ≤ e) (hi : e ≤ 33*thin/10) :
    Around (fun x y => |level e (y-x)| < 14*thin/10) 0 (bar h) := by
  have a : 0 < e := by unfold thin at lo; linarith
  have b : 0 < e*h := mul_pos a pos
  have c : e*h ≤ h := by unfold thin at hi; nlinarith
  unfold thin at lo hi
  simp only [Around,Along,bar,List.cons_append,List.nil_append,and_true,abs_lt,
    level,next,lower,upper,E,perp,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,
    Prod.snd_zero,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,thin]
  repeat' apply And.intro
  all_goals linarith

end VertexDecision.Lock.Plate
