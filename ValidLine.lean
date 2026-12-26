import Flare.Surface

namespace Flare.Elimination

def Good (strict : Bool) (v : ℝ) := 0 ≤ v ∧ (strict = true → 0 < v)
namespace Good
variable {a b : Bool} {c x y : ℝ}
theorem pos (h : 0 < x) : Good a x := ⟨h.le,fun _ => h⟩
theorem mono (h : Good a x) (e : x ≤ y) : Good a y :=
  ⟨h.1.trans e,fun t => (h.2 t).trans_le e⟩
theorem add (h : Good a x) (e : Good b y) : Good (a || b) (x+y) := by
  refine ⟨add_nonneg h.1 e.1,?_⟩
  intro k
  rcases Bool.or_eq_true_iff.mp k with k|k
  · exact add_pos_of_pos_of_nonneg (h.2 k) e.1
  · exact add_pos_of_nonneg_of_pos h.1 (e.2 k)
theorem scale (h : 0 < c) : Good a (c*x) ↔ Good a x := by
  simp only [Good,mul_nonneg_iff_of_pos_left h,mul_pos_iff_of_pos_left h]
end Good

private def Mid (R : ℝ → Prop) := ∀ x y z, R x → R y → min x y ≤ z → z ≤ max x y → R z

private theorem three {P Q R : ℝ → Prop} (p : Mid P) (q : Mid Q) (r : Mid R)
    {a b c : ℝ} (pa : P a) (pb : P b) (qa : Q a) (qc : Q c) (rb : R b) (rc : R c) :
    ∃ t, (P t ∧ Q t) ∧ (P t ∧ R t) := by
  rcases le_total a b with u|u <;> rcases le_total a c with v|v <;> rcases le_total b c with w|w
  all_goals
    first
    | exact ⟨a,⟨pa,qa⟩,pa,r b c a rb rc (by rw [min_le_iff];grind) (by rw [le_max_iff];grind)⟩
    | exact ⟨b,⟨pb,q a c b qa qc (by rw [min_le_iff];grind) (by rw [le_max_iff];grind)⟩,pb,rb⟩
    | exact ⟨c,⟨p a b c pa pb (by rw [min_le_iff];grind) (by rw [le_max_iff];grind),qc⟩,
          p a b c pa pb (by rw [min_le_iff];grind) (by rw [le_max_iff];grind),rc⟩

private theorem helly {α : Type} (xs : List α) (R : α → ℝ → Prop)
    (mid : ∀ i, Mid (R i)) (pairs : ∀ i ∈ xs, ∀ j ∈ xs, ∃ t, R i t ∧ R j t) :
    ∃ t, ∀ i ∈ xs, R i t := by
  induction xs generalizing R with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      obtain ⟨t,h,_⟩ := pairs x (by simp) x (by simp)
      exact ⟨t,by simpa⟩
    | cons y ys =>
      have m (i) : Mid (fun t => R x t ∧ R i t) :=
        fun a b c p q u v => ⟨mid x a b c p.1 q.1 u v,mid i a b c p.2 q.2 u v⟩
      obtain ⟨t,h⟩ := ih _ m (by
        intro i hi j hj
        have a := List.mem_cons_of_mem x hi
        have b := List.mem_cons_of_mem x hj
        obtain ⟨_,px,pi⟩ := pairs x (by simp) i a
        obtain ⟨_,qx,qj⟩ := pairs x (by simp) j b
        obtain ⟨_,ri,rj⟩ := pairs i a j b
        exact three (mid x) (mid i) (mid j) px qx pi ri qj rj)
      refine ⟨t,fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl|e
      · exact (h y (by simp)).1
      exact (h i e).2

variable {a b c d : ℝ} {s r : Bool}

theorem opposite (ha : 0 < a) (hb : b < 0) :
    (∃ x, Good s (a*x+c) ∧ Good r (b*x+d)) ↔ Good (s || r) (a*d-b*c) := by
  constructor
  · rintro ⟨x,p,q⟩
    have u := ((Good.scale (neg_pos.mpr hb)).mpr p).add ((Good.scale ha).mpr q)
    rwa [show -b*(a*x+c)+a*(b*x+d) = a*d-b*c by ring] at u
  intro h
  have hb0 := ne_of_lt hb
  refine ⟨(-c/a + -d/b)/2, (Good.scale (neg_pos.mpr hb)).mp ?_,(Good.scale ha).mp ?_⟩
  · rw [show -b*(a*((-c/a + -d/b)/2)+c) = (2:ℝ)⁻¹*(a*d-b*c) by field_simp;ring]
    exact (Good.scale (by norm_num)).mpr ⟨h.1,fun q => h.2 (by simp [q])⟩
  · rw [show a*(b*((-c/a + -d/b)/2)+d) = (2:ℝ)⁻¹*(a*d-b*c) by field_simp;ring]
    exact (Good.scale (by norm_num)).mpr ⟨h.1,fun q => h.2 (by simp [q])⟩

private theorem above (ha : 0 < a) {x : ℝ} (hx : -c/a < x) : Good s (a*x+c) := by
  have p := (div_lt_iff₀ ha).mp hx
  exact Good.pos (by linarith)

private theorem below (ha : a < 0) {x : ℝ} (hx : x < -c/a) : Good s (a*x+c) := by
  have p := (lt_div_iff_of_neg ha).mp hx
  exact Good.pos (by linarith)

theorem solo (zero : a = 0 → Good s c) : ∃ x, Good s (a*x+c) := by
  rcases lt_trichotomy a 0 with h|h|h
  · exact ⟨-c/a-1,below h (by linarith)⟩
  · exact ⟨0,by simpa using zero h⟩
  exact ⟨-c/a+1,above h (by linarith)⟩

theorem duo (p : a = 0 → Good s c) (q : b = 0 → Good r d)
    (lower : 0 < a → b < 0 → Good (s || r) (a*d-b*c))
    (upper : 0 < b → a < 0 → Good (r || s) (b*c-a*d)) :
    ∃ x, Good s (a*x+c) ∧ Good r (b*x+d) := by
  rcases lt_trichotomy a 0 with h|h|h
  · rcases lt_trichotomy b 0 with k|k|k
    · exact ⟨min (-c/a) (-d/b) - 1,
        below h (by linarith [min_le_left (-c/a) (-d/b)]),
        below k (by linarith [min_le_right (-c/a) (-d/b)])⟩
    · obtain ⟨x,hx⟩ := solo p
      exact ⟨x,hx,by simpa [k] using q k⟩
    · obtain ⟨x,l,u⟩ := (opposite k h).mpr (upper k h)
      exact ⟨x,u,l⟩
  · obtain ⟨x,hx⟩ := solo q
    exact ⟨x,by simpa [h] using p h,hx⟩
  rcases lt_trichotomy b 0 with k|k|k
  · exact (opposite h k).mpr (lower h k)
  · obtain ⟨x,hx⟩ := solo p
    exact ⟨x,hx,by simpa [k] using q k⟩
  exact ⟨max (-c/a) (-d/b) + 1,above h (by linarith [le_max_left (-c/a) (-d/b)]),
    above k (by linarith [le_max_right (-c/a) (-d/b)])⟩

theorem line {α : Type} (xs : List α) (active : α → Prop) (flag : α → Bool) (u v : α → ℝ) :
    (∃ x, ∀ i ∈ xs, active i → Good (flag i) (u i*x+v i)) ↔
      (∀ i ∈ xs, active i → u i = 0 → Good (flag i) (v i)) ∧
      (∀ i ∈ xs, ∀ j ∈ xs, active i → active j → 0 < u i → u j < 0 →
        Good (flag i || flag j) (u i*v j-u j*v i)) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨fun i hi p e => by simpa [e] using h i hi p,
      fun i hi j hj p q l r => (opposite l r).mp ⟨x,h i hi p,h j hj q⟩⟩
  rintro ⟨z,both⟩
  apply helly xs (fun i x => active i → Good (flag i) (u i*x+v i))
  · intro i x y z lx ly lo hi p
    rcases le_total (u i) 0 with b|b
    · rcases le_max_iff.mp hi with e|e
      · exact (lx p).mono (add_le_add_left (mul_le_mul_of_nonpos_left e b) _)
      exact (ly p).mono (add_le_add_left (mul_le_mul_of_nonpos_left e b) _)
    rcases min_le_iff.mp lo with e|e
    · exact (lx p).mono (add_le_add_left (mul_le_mul_of_nonneg_left e b) _)
    exact (ly p).mono (add_le_add_left (mul_le_mul_of_nonneg_left e b) _)
  intro i hi j hj
  by_cases p : active i
  · by_cases q : active j
    · simpa only [p,q,true_implies] using duo (z i hi p) (z j hj q)
        (both i hi j hj p q) (both j hj i hi q p)
    simpa [p,q] using solo (z i hi p)
  by_cases q : active j
  · simpa [p,q] using solo (z j hj q)
  exact ⟨0,by simp [p,q]⟩

end Flare.Elimination
