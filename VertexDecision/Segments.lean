import VertexDecision.Pendant

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

def Short (w : ℝ) (p q : V2) := sq2 (q-p) < w^2

def Trail (R : V2 → V2 → Prop) (xs : List V2) (z : V2) : Prop :=
  match xs with
  | [] => True
  | x :: rest => Along R x (rest ++ [z])

variable {R T : V2 → V2 → Prop} {xs ys : List V2} {x y z : V2} {s t u w : ℝ}

theorem Along.join (h : Along R x (xs ++ [y])) (k : Along R y ys) :
    Along R x (xs ++ y :: ys) := by
  induction xs generalizing x with
  | nil =>
    simp only [List.nil_append,Along] at h ⊢
    exact ⟨h.1,k⟩
  | cons a l ih =>
    simp only [List.cons_append,Along] at h ⊢
    exact ⟨h.1,ih h.2⟩

theorem Trail.join (h : Trail R xs y) (head : ys.head? = some y) (k : Trail R ys z) :
    Trail R (xs ++ ys) z := by
  cases xs with
  | nil => exact k
  | cons a l =>
    cases ys with
    | nil => simp at head
    | cons b r =>
      obtain rfl : b = y := by simpa using head
      simp only [Trail,List.cons_append,List.append_assoc] at h k ⊢
      exact h.join k

theorem Trail.map (f : V2 → V2) (step : ∀ x y, R x y → T (f x) (f y))
    (h : Trail R xs z) : Trail T (xs.map f) (f z) := by
  cases xs with
  | nil => exact True.intro
  | cons a l =>
    simp only [Trail,List.map_cons] at h ⊢
    simpa using Along.map f step h

theorem Short.turn (h : Short w x y) : Short w (Plate.turn x) (Plate.turn y) := by
  have e : sq2 (Plate.turn y-Plate.turn x) = sq2 (y-x) := by
    simp [Plate.turn,sq2,dot2]
    ring
  unfold Short
  rw [e]
  exact h

theorem bend_start (s : ℝ) (x y : V2) : bend s x y 0 = x := by simp [bend]
theorem bend_end (s : ℝ) (x y : V2) : bend s x y 1 = y := by simp [bend]

theorem secant (s : ℝ) (x y : V2) (t u : ℝ) :
    bend s x y u - bend s x y t =
    (u-t) • ((y-x) - (delta s ^ 2 * (1-u-t)) • perp (y-x)) := by
  apply Prod.ext <;> simp [bend,delta] <;> ring

theorem secant_sq (s : ℝ) (x y : V2) (t u : ℝ) :
    sq2 (bend s x y u - bend s x y t) =
      (u-t)^2 * ((1+(delta s ^ 2 * (1-u-t))^2) * sq2 (y-x)) := by
  rw [secant]
  generalize delta s ^ 2 * (1-u-t) = h
  simp [sq2,dot2,perp]
  ring

theorem secant_bound (pos : 0 < s) (sm : s ≤ 1/10000)
    (lo : t ∈ Set.Icc (0:ℝ) 1) (hi : u ∈ Set.Icc (0:ℝ) 1) :
    |delta s ^ 2 * (1-u-t)| ≤ 1/1000000 := by
  obtain ⟨p,q,_,_,_,_,_⟩ := grade_range pos sm
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  have e : |1-u-t| ≤ 1 := abs_le.mpr ⟨by linarith [lo.2,hi.2],by linarith [lo.1,hi.1]⟩
  nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg (delta s))]

theorem secant_length (pos : 0 < s) (sm : s ≤ 1/10000)
    (lo : t ∈ Set.Icc (0:ℝ) 1) (hi : u ∈ Set.Icc (0:ℝ) 1)
    {r : ℝ} (step : |u-t| ≤ r) (size : Short w x y) :
    sq2 (bend s x y u - bend s x y t) ≤ r^2 * (101/100 * w^2) := by
  rw [secant_sq]
  have bd := secant_bound pos sm lo hi
  have a := sq_le_sq' (abs_le.mp bd).1 (abs_le.mp bd).2
  have b := sq_le_sq' (abs_le.mp step).1 (abs_le.mp step).2
  exact mul_le_mul b (mul_le_mul (by linarith) size.le (Plane.sq_nonneg _) (by norm_num))
    (mul_nonneg (by positivity) (Plane.sq_nonneg _)) (by positivity)

theorem curved_turn (s : ℝ) (x y : V2) (t u v : ℝ)
    (pos : 0 < s) (ne : x ≠ y) (lt : t < u) (gt : u < v) :
    0 < det (bend s x y u-bend s x y t) (bend s x y v-bend s x y t) := by
  have e : det (bend s x y u-bend s x y t) (bend s x y v-bend s x y t) =
      delta s ^ 2 * (u-t)*(v-t)*(v-u)*sq2 (y-x) := by
    rw [secant,secant]
    simp [det,perp,sq2,dot2]
    ring
  have p : 0 < sq2 (y-x) := by
    by_contra! h
    simp [sq2,dot2] at h
    exact ne (Prod.ext (by nlinarith [sq_nonneg (y.2-x.2)])
      (by nlinarith [sq_nonneg (y.1-x.1)]))
  rw [e]
  have q := sub_pos.mpr lt
  have r := sub_pos.mpr gt
  have h := sub_pos.mpr (lt.trans gt)
  unfold delta
  positivity

def onArc (s : ℝ) (x y z : V2) := ∃ t ∈ Set.Icc (0:ℝ) 1, z = bend s x y t

theorem arc_size (pos : 0 < s) (sm : s ≤ 1/10000) {p q : V2}
    (a : onArc s x y p) (b : onArc s x y q) (size : Short w x y) :
    sq2 (q-p) ≤ 101/100*w^2 := by
  obtain ⟨t,ht,rfl⟩ := a
  obtain ⟨u,hu,rfl⟩ := b
  have h : |u-t| ≤ 1 := abs_le.mpr
    ⟨by linarith [ht.2,hu.1],by linarith [ht.1,hu.2]⟩
  simpa using secant_length pos sm ht hu h size

theorem along_of_all (Q : V2 → Prop) (q : Q x)
    (r : ∀ y ∈ xs, Q y) (step : ∀ u v, Q u → Q v → R u v) : Along R x xs := by
  induction xs generalizing x with
  | nil => exact True.intro
  | cons a l ih =>
    have ha := r a List.mem_cons_self
    exact ⟨step _ _ q ha,ih ha (fun _ h => r _ (List.mem_cons_of_mem _ h))⟩

end VertexDecision.Lock.Plate
