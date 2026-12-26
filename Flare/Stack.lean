import Flare.Layout

noncomputable section
namespace Flare.Stack

abbrev Level (n : ℕ) := Fin (n + 2)
abbrev Vertex (n : ℕ) := Level n × Bool × Bool
abbrev Facet (n : ℕ) := Bool ⊕ (Level n × Bool)

theorem vertex_count (n : ℕ) : Fintype.card (Vertex n) = 4 * n + 8 := by
  simp [Vertex, Level, Fintype.card_prod]
  omega

theorem facet_count (n : ℕ) : Fintype.card (Facet n) = 2 * n + 6 := by
  simp [Facet, Level, Fintype.card_sum, Fintype.card_prod]
  omega

variable {n : ℕ}

def N (n : ℕ) : ℝ := n + 1
def K (n : ℕ) := (N n + 3)^2
def sg (s : Bool) : ℝ := if s then 1 else -1
def X (k : Level n) : ℝ :=
  K n - 2 * k.val - (k.val : ℝ)^2 - if k.val % 2 = 0 then 1 else 0
def Y (k : Level n) : ℝ :=
  K n - 2 * (N n - k.val) - (N n - k.val)^2 - if k.val % 2 = 0 then 0 else 1

def point (v : Vertex n) : V3 := (sg v.2.1 * X v.1, sg v.2.2 * Y v.1, v.1.val)

def normal : Facet n → V3
  | .inl s => (0, 0, sg s)
  | .inr (j, s) =>
      if j.val % 2 = 0 then (sg s, 0, 2 + 2 * j.val)
      else (0, sg s, -(2 + 2 * (N n - j.val)))

def offset : Facet n → ℝ
  | .inl s => if s then N n else 0
  | .inr (j, _) =>
      if j.val % 2 = 0 then K n + (j.val : ℝ)^2 - 1
      else K n + (N n - j.val)^2 - 1 - (2 + 2 * (N n - j.val)) * N n

def signAt (j : Level n) (v : Vertex n) : Bool :=
  if j.val % 2 = 0 then v.2.1 else v.2.2

def near (j k : Level n) : Prop := j.val ≤ k.val + 1 ∧ k.val ≤ j.val + 1

def Inc : Facet n → Vertex n → Prop
  | .inl s, v => v.1.val = if s then n + 1 else 0
  | .inr (j, s), v => near j v.1 ∧ s = signAt j v

instance (f : Facet n) (v : Vertex n) : Decidable (Inc f v) := by
  cases f with
  | inl s => unfold Inc; infer_instance
  | inr j => cases j; unfold Inc near; infer_instance

theorem level_le (k : Level n) : (k.val : ℝ) ≤ N n := by
  unfold N
  exact_mod_cast (show k.val ≤ n + 1 by omega)

private theorem base_pos {u : ℝ} (hu : 0 ≤ u) (le : u ≤ N n) :
    1 < K n - 2 * u - u^2 := by
  have h := (sq_le_sq₀ hu (hu.trans le)).mpr le
  unfold K
  nlinarith

theorem X_pos (k : Level n) : 0 < X k := by
  have h := base_pos (Nat.cast_nonneg k.val) (level_le k)
  unfold X
  split <;> linarith

theorem Y_pos (k : Level n) : 0 < Y k := by
  have h := base_pos (sub_nonneg.mpr (level_le k)) (sub_le_self _ (Nat.cast_nonneg k.val))
  unfold Y
  split <;> linarith

private theorem squared_gap (j k : Level n) (diff : j ≠ k) :
    1 ≤ ((j.val : ℝ) - k.val)^2 := by
  have ne : j.val ≠ k.val := fun eq => diff (Fin.ext eq)
  by_cases h : j.val < k.val
  · have le : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
    nlinarith [sq_nonneg ((k.val : ℝ) - j.val - 1)]
  · have le : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show k.val + 1 ≤ j.val by omega)
    nlinarith [sq_nonneg ((j.val : ℝ) - k.val - 1)]

private def gap (j k : Level n) : ℝ :=
  ((j.val : ℝ) - k.val)^2 - if j.val % 2 = k.val % 2 then 0 else 1

private theorem gap_info (j k : Level n) :
    0 ≤ gap j k ∧ (gap j k = 0 ↔ near j k) := by
  have same : j.val = k.val ∨ j.val + 1 = k.val ∨ k.val + 1 = j.val ∨ ¬near j k := by
    unfold near
    omega
  rcases same with e | left | right | far
  · rw [Fin.ext e]
    simp [gap, near]
  · have diff : j.val % 2 ≠ k.val % 2 := by omega
    have e : (j.val : ℝ) + 1 = k.val := by exact_mod_cast left
    have u : near j k := by unfold near; omega
    rw [gap, ite_eq_right diff, ← e]
    simp [u]
  · have diff : j.val % 2 ≠ k.val % 2 := by omega
    have e : (k.val : ℝ) + 1 = j.val := by exact_mod_cast right
    have u : near j k := by unfold near; omega
    rw [gap, ite_eq_right diff, ← e]
    simp [u]
  · have strict : 1 < ((j.val : ℝ) - k.val)^2 := by
      unfold near at far
      by_cases h : j.val ≤ k.val + 1
      · have le : (j.val : ℝ) + 2 ≤ k.val := by exact_mod_cast (show j.val + 2 ≤ k.val by omega)
        nlinarith [sq_nonneg ((k.val : ℝ) - j.val - 2)]
      · have le : (k.val : ℝ) + 2 ≤ j.val := by exact_mod_cast (show k.val + 2 ≤ j.val by omega)
        nlinarith [sq_nonneg ((j.val : ℝ) - k.val - 2)]
    have gt : 0 < gap j k := by unfold gap; split <;> linarith
    exact ⟨gt.le, iff_of_false (ne_of_gt gt) far⟩

private def width (j k : Level n) : ℝ := if j.val % 2 = 0 then X k else Y k

private theorem slack (j : Level n) (s : Bool) (v : Vertex n) :
    offset (.inr (j,s)) - dot3 (normal (.inr (j,s))) (point v) =
      gap j v.1 + (1 - sg s * sg (signAt j v)) * width j v.1 := by
  by_cases hj : j.val % 2 = 0
  · by_cases hk : v.1.val % 2 = 0
    · simp [offset, normal, point, dot3, gap, signAt, width, X, hj, hk]
      ring
    · have one : v.1.val % 2 = 1 := by omega
      simp [offset, normal, point, dot3, gap, signAt, width, X, hj, one]
      ring
  · have one : j.val % 2 = 1 := by omega
    by_cases hk : v.1.val % 2 = 0
    · simp [offset, normal, point, dot3, gap, signAt, width, Y, one, hk]
      ring
    · have one' : v.1.val % 2 = 1 := by omega
      simp [offset, normal, point, dot3, gap, signAt, width, Y, one, one']
      ring

private theorem penalty {z : ℝ} (h : 0 < z) (s t : Bool) :
    0 ≤ (1 - sg s * sg t) * z ∧ ((1 - sg s * sg t) * z = 0 ↔ s = t) := by
  cases s <;> cases t <;> norm_num [sg] <;> constructor <;> linarith

theorem facet_info (f : Facet n) (v : Vertex n) :
    dot3 (normal f) (point v) ≤ offset f ∧
    (dot3 (normal f) (point v) = offset f ↔ Inc f v) := by
  cases f with
  | inl s =>
    cases s
    · simp [offset, normal, Inc, dot3, point, sg]
    · simp [offset, normal, Inc, dot3, point, sg, N]
      exact_mod_cast (show v.1.val ≤ n + 1 ∧ (v.1.val = n + 1 ↔ v.1.val = n + 1) from
        ⟨by omega, Iff.rfl⟩)
  | inr j =>
    obtain ⟨j,s⟩ := j
    have w : 0 < width j v.1 := by unfold width; split; exact X_pos _; exact Y_pos _
    obtain ⟨p, peq⟩ := penalty w s (signAt j v)
    obtain ⟨g, geq⟩ := gap_info j v.1
    have identity := slack j s v
    constructor
    · exact sub_nonneg.mp (identity.symm ▸ add_nonneg g p)
    · rw [Inc, ← geq, ← peq]
      constructor
      · intro e
        rw [e, sub_self] at identity
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨e,h⟩
        rw [e,h,add_zero] at identity
        exact (sub_eq_zero.mp identity).symm

theorem support (f : Facet n) (v : Vertex n) :
    dot3 (normal f) (point v) ≤ offset f := (facet_info f v).1

theorem tight (f : Facet n) (v : Vertex n) :
    dot3 (normal f) (point v) = offset f ↔ Inc f v := (facet_info f v).2

theorem strict {f : Facet n} {v : Vertex n} (h : ¬Inc f v) :
    dot3 (normal f) (point v) < offset f := lt_of_le_of_ne (support f v) (mt (tight f v).mp h)

def view (v : Vertex n) : V3 :=
  ((N n - v.1.val + 1) * sg v.2.1, ((v.1.val : ℝ) + 1) * sg v.2.2, 0)

private def score (k j : Level n) : ℝ :=
  (N n - k.val + 1) * X j + ((k.val : ℝ) + 1) * Y j

private theorem score_lt {k j : Level n} (h : k ≠ j) : score k j < score k k := by
  have m : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
  have u := level_le k
  have p : 0 ≤ N n + 2 := by linarith
  have b := mul_le_mul_of_nonneg_left (squared_gap k j h) p
  unfold score X Y
  split_ifs <;> linarith only [b, m, u]

private theorem score_gap (v w : Vertex n) :
    dot3 (view v) (point w) ≤ score v.1 w.1 ∧
    (dot3 (view v) (point w) = score v.1 w.1 ↔ v.2 = w.2) := by
  let t := (1 - sg v.2.1 * sg w.2.1) * X w.1
  let u := (1 - sg v.2.2 * sg w.2.2) * Y w.1
  let a := N n - v.1.val + 1
  let b := (v.1.val : ℝ) + 1
  have ha : 0 < a := add_pos_of_nonneg_of_pos (sub_nonneg.mpr (level_le v.1)) one_pos
  have hb : 0 < b := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have h1 : 0 ≤ t ∧ (t = 0 ↔ v.2.1 = w.2.1) := penalty (X_pos w.1) _ _
  have h2 : 0 ≤ u ∧ (u = 0 ↔ v.2.2 = w.2.2) := penalty (Y_pos w.1) _ _
  have e : score v.1 w.1 - dot3 (view v) (point w) = a*t + b*u := by
    unfold score dot3 view point
    dsimp [t,u,a,b]
    ring
  have p := mul_nonneg ha.le h1.1
  have q := mul_nonneg hb.le h2.1
  constructor
  · exact sub_nonneg.mp (e.symm ▸ add_nonneg p q)
  · rw [Prod.ext_iff, ← h1.2, ← h2.2]
    constructor
    · intro eq
      rw [eq, sub_self] at e
      exact ⟨(mul_eq_zero.mp (show a*t = 0 by linarith)).resolve_left ha.ne',
        (mul_eq_zero.mp (show b*u = 0 by linarith)).resolve_left hb.ne'⟩
    · rintro ⟨qt,qu⟩
      rw [qt,qu,mul_zero,mul_zero,zero_add] at e
      exact (sub_eq_zero.mp e).symm

theorem view_pos (v : Vertex n) : 0 < dot3 (view v) (point v) := by
  rw [(score_gap v v).2.mpr rfl]
  exact add_pos
    (mul_pos (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (level_le v.1)) one_pos) (X_pos v.1))
    (mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) (Y_pos v.1))

theorem exposed {v w : Vertex n} (hne : v ≠ w) :
    dot3 (view v) (point w) < dot3 (view v) (point v) := by
  rw [(score_gap v v).2.mpr rfl]
  by_cases eq : v.1 = w.1
  · rw [eq]
    exact lt_of_le_of_ne ((congrArg (fun z => score z w.1) eq) ▸ (score_gap v w).1)
      (fun h => hne (Prod.ext eq ((score_gap v w).2.mp (by rw [eq]; exact h))))
  · exact (score_gap v w).1.trans_lt (score_lt eq)

def other (j : Level n) (v : Vertex n) : Bool :=
  if j.val % 2 = 0 then v.2.2 else v.2.1

def lower (v : Vertex n) : Facet n :=
  if h : v.1.val = 0 then .inl false
  else .inr (⟨v.1.val - 1, by omega⟩, other v.1 v)

def upper (v : Vertex n) : Facet n :=
  if h : v.1.val = n + 1 then .inl true
  else .inr (⟨v.1.val + 1, by omega⟩, other v.1 v)

def facet (v : Vertex n) : Fin 3 → Facet n
  | 0 => lower v
  | 1 => .inr (v.1, signAt v.1 v)
  | _ => upper v

def rank : Facet n → ℕ
  | .inl false => 0
  | .inl true => n + 3
  | .inr (j, _) => j.val + 1

theorem facet_rank (v : Vertex n) (i : Fin 3) :
    rank (facet v i) = v.1.val + i.val := by
  fin_cases i
  · change rank (lower v) = v.1.val + 0
    unfold lower
    split <;> simp only [rank] <;> omega
  · rfl
  · change rank (upper v) = v.1.val + 2
    unfold upper
    split <;> simp only [rank]
    omega

theorem facet_injective (v : Vertex n) : Function.Injective (facet v) := by
  intro i j eq
  have h := congrArg rank eq
  rw [facet_rank, facet_rank] at h
  exact Fin.ext (Nat.add_left_cancel h)

private theorem alternate (j k : Level n) (v : Vertex n)
    (h : j.val + 1 = k.val ∨ k.val + 1 = j.val) : signAt j v = other k v := by
  unfold signAt other
  split_ifs <;> (first | rfl | omega)

theorem inc_lower (v w : Vertex n) :
    Inc (facet v 0) w ↔ w.1.val ≤ v.1.val ∧ v.1.val ≤ w.1.val + 2 ∧
      (v.1.val ≠ 0 → other v.1 v = other v.1 w) := by
  change Inc (lower v) w ↔ _
  unfold lower
  split
  · simp only [Inc, Bool.false_eq_true, ite_false]
    omega
  · rename_i h
    rw [Inc, alternate ⟨v.1.val - 1, by omega⟩ v.1 w (by simp only; omega)]
    simp only [near, h, ne_eq, not_false_eq_true, true_implies]
    rw [← and_assoc (a := w.1.val ≤ v.1.val)]
    apply and_congr_left
    intro _
    omega

theorem inc_middle (v w : Vertex n) :
    Inc (facet v 1) w ↔ near v.1 w.1 ∧ signAt v.1 v = signAt v.1 w :=
  Iff.rfl

theorem inc_upper (v w : Vertex n) :
    Inc (facet v 2) w ↔ v.1.val ≤ w.1.val ∧ w.1.val ≤ v.1.val + 2 ∧
      (v.1.val ≠ n + 1 → other v.1 v = other v.1 w) := by
  change Inc (upper v) w ↔ _
  unfold upper
  split
  · simp only [Inc, ite_true]
    omega
  · rename_i h
    rw [Inc, alternate ⟨v.1.val + 1, by omega⟩ v.1 w (Or.inr rfl)]
    simp only [near, h, ne_eq, not_false_eq_true, true_implies]
    rw [← and_assoc (a := v.1.val ≤ w.1.val)]
    apply and_congr_left
    intro _
    omega

theorem facet_mem (v : Vertex n) (i : Fin 3) : Inc (facet v i) v := by
  fin_cases i
  · exact (inc_lower _ _).mpr ⟨le_rfl, by omega, fun _ => rfl⟩
  · exact (inc_middle _ _).mpr ⟨by unfold near; omega, rfl⟩
  · exact (inc_upper _ _).mpr ⟨le_rfl, by omega, fun _ => rfl⟩

theorem inc_iff (f : Facet n) (v : Vertex n) : Inc f v ↔ ∃ i, facet v i = f := by
  constructor
  · cases f with
    | inl b =>
      cases b
      · intro h
        change v.1.val = 0 at h
        exact ⟨0, by change lower v = _; simp [lower, h]⟩
      · intro h
        change v.1.val = n + 1 at h
        exact ⟨2, by change upper v = _; simp [upper, h]⟩
    | inr a =>
      obtain ⟨j, s⟩ := a
      rintro ⟨hj, rfl⟩
      unfold near at hj
      by_cases same : v.1 = j
      · refine ⟨1, ?_⟩
        change Sum.inr (v.1, signAt v.1 v) = _
        rw [same]
      have diff : v.1.val ≠ j.val := fun e => same (Fin.ext e)
      rw [alternate _ v.1 v (by omega)]
      by_cases less : j.val < v.1.val
      · refine ⟨0, ?_⟩
        change lower v = _
        rw [lower, dite_eq_right (by omega)]
        exact congrArg (fun k => Sum.inr (k, other v.1 v)) (Fin.ext (by simp only; omega))
      · refine ⟨2, ?_⟩
        change upper v = _
        rw [upper, dite_eq_right (by omega)]
        exact congrArg (fun k => Sum.inr (k, other v.1 v)) (Fin.ext (by simp only; omega))
  · rintro ⟨i, rfl⟩
    exact facet_mem v i

theorem facet_nonempty (f : Facet n) : ∃ v, Inc f v := by
  cases f with
  | inl b =>
    cases b
    · exact ⟨(⟨0, by omega⟩, false, false), rfl⟩
    · exact ⟨(⟨n+1, by omega⟩, false, false), rfl⟩
  | inr a =>
    obtain ⟨j, s⟩ := a
    exact ⟨(j, s, s), by simp [Inc, near, signAt]⟩

private def across (v : Vertex n) : Vertex n :=
  if v.1.val % 2 = 0 then (v.1, v.2.1, !v.2.2) else (v.1, !v.2.1, v.2.2)

private def central (v : Vertex n) : Vertex n :=
  if v.1.val % 2 = 0 then (v.1, !v.2.1, v.2.2) else (v.1, v.2.1, !v.2.2)

private def higher (v : Vertex n) : Vertex n :=
  if h : v.1.val = n+1 then across v else (⟨v.1.val + 1, by omega⟩, v.2)

private def lowerPt (v : Vertex n) : Vertex n :=
  if v.1.val = 0 then across v else (⟨v.1.val - 1, by omega⟩, v.2)

def neighbor (v : Vertex n) : Fin 3 → Vertex n
  | 0 => higher v
  | 1 => central v
  | _ => lowerPt v

private theorem across_info (v : Vertex n) :
    (across v).1 = v.1 ∧ signAt v.1 (across v) = signAt v.1 v ∧
    other v.1 (across v) = !other v.1 v := by
  unfold across signAt other
  split <;> simp_all

private theorem central_info (v : Vertex n) :
    (central v).1 = v.1 ∧ signAt v.1 (central v) = !signAt v.1 v ∧
    other v.1 (central v) = other v.1 v := by
  unfold central signAt other
  split <;> simp_all

private theorem higher_info (v : Vertex n) :
    ¬Inc (facet v 0) (higher v) ∧ Inc (facet v 1) (higher v) ∧ Inc (facet v 2) (higher v) := by
  rw [inc_lower, inc_middle, inc_upper]
  unfold higher
  split
  · obtain ⟨k, p, q⟩ := across_info v
    rw [k, p, q]
    simp [near]
    refine ⟨fun e => ?_, by assumption⟩
    have hv : v.1.val = 0 := congrArg Fin.val e
    omega
  · simp [signAt, other, near]
    omega

private theorem lowerPt_info (v : Vertex n) :
    Inc (facet v 0) (lowerPt v) ∧ Inc (facet v 1) (lowerPt v) ∧ ¬Inc (facet v 2) (lowerPt v) := by
  rw [inc_lower, inc_middle, inc_upper]
  unfold lowerPt
  split
  · obtain ⟨k, p, q⟩ := across_info v
    rw [k, p, q]
    simp [near]
    exact ⟨Fin.ext (by assumption), by omega⟩
  · simp [signAt, other, near]
    omega

private theorem central_inc (v : Vertex n) :
    Inc (facet v 0) (central v) ∧ ¬Inc (facet v 1) (central v) ∧ Inc (facet v 2) (central v) := by
  rw [inc_lower, inc_middle, inc_upper]
  obtain ⟨k, p, q⟩ := central_info v
  rw [k,p,q]
  simp

theorem inc_neighbor (v : Vertex n) (i j : Fin 3) :
    Inc (facet v i) (neighbor v j) ↔ i ≠ j := by
  obtain ⟨a0, a1, a2⟩ := higher_info v
  obtain ⟨b0, b1, b2⟩ := central_inc v
  obtain ⟨c0, c1, c2⟩ := lowerPt_info v
  fin_cases i <;> fin_cases j <;>
    first | exact iff_of_false (by assumption) (by decide) | exact iff_of_true (by assumption) (by decide)

theorem neighbor_ne (v : Vertex n) (i : Fin 3) : neighbor v i ≠ v := by
  intro eq
  have h := facet_mem v i
  exact ((inc_neighbor v i i).mp (eq.symm ▸ h)) rfl

theorem neighbor_injective (v : Vertex n) : Function.Injective (neighbor v) := by
  intro i j eq
  by_contra ne
  have h := (inc_neighbor v i j).mpr ne
  rw [← eq] at h
  exact (inc_neighbor v i i).mp h rfl

private theorem same_signs (k : Level n) {v w : Vertex n}
    (h : signAt k v = signAt k w) (g : other k v = other k w) : v.2 = w.2 := by
  unfold signAt at h
  unfold other at g
  split_ifs at h g
  · exact Prod.ext h g
  · exact Prod.ext g h

private theorem flip {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | rfl | contradiction

private theorem eq_across {v w : Vertex n}
    (e : w.1.val = v.1.val) (h : signAt v.1 v = signAt v.1 w) :
    w = v ∨ w = across v := by
  by_cases eq : other v.1 w = other v.1 v
  · exact .inl (Prod.ext (Fin.ext e) (same_signs v.1 h.symm eq))
  obtain ⟨a, b, c⟩ := across_info v
  exact .inr (Prod.ext ((Fin.ext e).trans a.symm)
    (same_signs v.1 (h.symm.trans b.symm) ((flip eq).trans c.symm)))

private theorem eq_central {v w : Vertex n}
    (e : w.1.val = v.1.val) (h : other v.1 v = other v.1 w) :
    w = v ∨ w = central v := by
  by_cases eq : signAt v.1 w = signAt v.1 v
  · exact .inl (Prod.ext (Fin.ext e) (same_signs v.1 eq h.symm))
  obtain ⟨a, b, c⟩ := central_info v
  exact .inr (Prod.ext ((Fin.ext e).trans a.symm)
    (same_signs v.1 ((flip eq).trans b.symm) (h.symm.trans c.symm)))

theorem edge_unique {v w : Vertex n} {i : Fin 3}
    (h : ∀ j, j ≠ i → Inc (facet v j) w) : w = v ∨ w = neighbor v i := by
  fin_cases i
  · obtain ⟨m,s⟩ := (inc_middle v w).mp (h 1 (by decide))
    obtain ⟨a,_,t⟩ := (inc_upper v w).mp (h 2 (by decide))
    unfold near at m
    change w = v ∨ w = higher v
    unfold higher
    split
    · exact eq_across (by omega) s
    · rename_i ne
      have both := (same_signs v.1 s (t ne)).symm
      by_cases e : w.1.val = v.1.val
      · exact .inl (Prod.ext (Fin.ext e) both)
      · exact .inr (Prod.ext (Fin.ext (by simp only; omega)) both)
  · obtain ⟨a,_,s⟩ := (inc_lower v w).mp (h 0 (by decide))
    obtain ⟨b,_,t⟩ := (inc_upper v w).mp (h 2 (by decide))
    apply eq_central (by omega)
    by_cases e : v.1.val = 0
    · exact t (by omega)
    · exact s e
  · obtain ⟨a,_,t⟩ := (inc_lower v w).mp (h 0 (by decide))
    obtain ⟨m,s⟩ := (inc_middle v w).mp (h 1 (by decide))
    unfold near at m
    change w = v ∨ w = lowerPt v
    unfold lowerPt
    split
    · exact eq_across (by omega) s
    · rename_i ne
      have both := (same_signs v.1 s (t ne)).symm
      by_cases e : w.1.val = v.1.val
      · exact .inl (Prod.ext (Fin.ext e) both)
      · exact .inr (Prod.ext (Fin.ext (by simp only; omega)) both)

private abbrev Adj (u v : Vertex n) := ∃ i, neighbor u i = v

private def base (v : Vertex n) : Vertex n := (⟨0, by omega⟩, v.2)

private theorem vertical (v : Vertex n) :
    Relation.ReflTransGen Adj v (base v) ∧ Relation.ReflTransGen Adj (base v) v := by
  suffices ∀ m : ℕ, ∀ w : Vertex n, w.1.val = m →
      Relation.ReflTransGen Adj w (base w) ∧ Relation.ReflTransGen Adj (base w) w from
    this _ v rfl
  intro m
  induction m with
  | zero =>
    intro w h
    have e : base w = w := Prod.ext (Fin.ext h.symm) rfl
    rw [e]
    exact ⟨.refl, .refl⟩
  | succ m ih =>
    intro w h
    let u : Vertex n := (⟨m, by omega⟩, w.2)
    have low : Adj w u := by
      refine ⟨2, ?_⟩
      change lowerPt w = u
      rw [lowerPt, ite_eq_right (by omega)]
      exact Prod.ext (Fin.ext (by simp only [u]; omega)) rfl
    have high : Adj u w := by
      refine ⟨0, ?_⟩
      change higher u = w
      rw [higher, dite_eq_right (by simp only [u]; omega)]
      exact Prod.ext (Fin.ext h.symm) rfl
    obtain ⟨p,q⟩ := ih u rfl
    exact ⟨p.head low, q.tail high⟩

private theorem bottom (s t : Bool × Bool) :
    Relation.ReflTransGen (Adj (n := n)) (⟨0, by omega⟩, s) (⟨0, by omega⟩, t) := by
  apply Relation.ReflTransGen.trans (b := (⟨0, by omega⟩, t.1, s.2))
  · by_cases e : s.1 = t.1
    · rw [← e]
    · exact .single ⟨1, Prod.ext rfl (Prod.ext (flip (Ne.symm e)).symm rfl)⟩
  · by_cases e : s.2 = t.2
    · rw [e]
    · exact .single ⟨2, Prod.ext rfl (Prod.ext rfl (flip (Ne.symm e)).symm)⟩

theorem connected (v w : Vertex n) :
    Relation.ReflTransGen (fun a b => ∃ i, neighbor a i = b) v w :=
  (vertical v).1.trans ((bottom (n := n) v.2 w.2).trans (vertical w).2)

end Flare.Stack
