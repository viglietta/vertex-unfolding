import VertexDecision.Spine

namespace VertexDecision.Trace

abbrev Pt := ℤ × ℤ

def near (u : ℤ) (p q : Pt) := |p.1-q.1| < u ∧ |p.2-q.2| < u

def wing (u x y : ℤ) :=
  (x = 10*u ∧ 0 ≤ y ∧ y ≤ 16*u) ∨
  (10*u ≤ x ∧ x ≤ 12*u ∧ (y = 8*u ∨ y = 16*u))

def regular (u : ℤ) (first : Bool) (x y : ℤ) :=
  (x = 0 ∧ (-(4*u) ≤ y ∨ (first = true ∧ -(20*u) ≤ y)) ∧ y ≤ 4*u) ∨
  (y = 0 ∧ -(12*u) ≤ x ∧ x ≤ 12*u) ∨ wing u x y ∨ wing u (-x) (-y)

def branch (u x y : ℤ) :=
  (0 ≤ x ∧ x ≤ 5*u ∧ y = 0) ∨ (x = 5*u ∧ 0 ≤ y ∧ y ≤ 8*u) ∨
  (5*u ≤ x ∧ x ≤ 12*u ∧ y = 8*u)

def middle (u x y : ℤ) :=
  (x = 0 ∧ -(4*u) ≤ y ∧ y ≤ 4*u) ∨ branch u x y ∨ branch u (-x) (-y)

inductive Node
  | main (i j : ℕ)
  | aux (i j : ℕ)
  deriving DecidableEq

def Node.col : Node → ℕ
  | .main i _ => i
  | .aux i _ => i+1

def Node.row : Node → ℕ
  | .main _ j => j
  | .aux _ j => j

def Node.Y (u : ℤ) : Node → ℤ
  | .main _ j => 32*u*j
  | .aux _ j => 32*u*j+16*u

def Node.foot (u : ℤ) (p : Pt) (v : Node) :=
  let x := p.1-32*u*v.col
  let y := p.2-v.Y u
  match v with
  | .main i _ => regular u (decide (i=0)) x y
  | .aux _ _ => middle u x y

variable {u x y z w : ℤ} {i j : ℕ} {p q : Pt}

theorem span (v : Node) (h : v.foot u p) : |p.1-32*u*v.col| ≤ 12*u := by
  rw [abs_le]
  cases v <;> simp only [Node.foot,regular,wing,middle,branch] at h <;> omega

theorem gap (up : 0 < u) (a b : ℤ) :
    (a = b ∧ 32*u*a = 32*u*b) ∨
    (a+1 = b ∧ 32*u*a+32*u = 32*u*b) ∨
    (b+1 = a ∧ 32*u*b+32*u = 32*u*a) ∨
    32*u*a+64*u ≤ 32*u*b ∨ 32*u*b+64*u ≤ 32*u*a := by
  rcases lt_trichotomy a b with h|h|h
  · by_cases t : a+1 = b
    · exact .inr (.inl ⟨t,by rw [← t]; ring⟩)
    have k := mul_le_mul_of_nonneg_left (show a+2 ≤ b by omega) (show 0 ≤ 32*u by omega)
    rw [mul_add] at k
    omega
  · exact .inl ⟨h,by rw [h]⟩
  · by_cases t : b+1 = a
    · exact .inr (.inr (.inl ⟨t,by rw [← t]; ring⟩))
    have k := mul_le_mul_of_nonneg_left (show b+2 ≤ a by omega) (show 0 ≤ 32*u by omega)
    rw [mul_add] at k
    omega

theorem same_col (up : 0 < u) {v t : Node}
    (a : v.foot u p) (b : t.foot u q) (h : near u p q) : v.col = t.col := by
  have := gap up v.col t.col
  have hp := span v a
  have hq := span t b
  simp only [near,abs_lt] at h
  rw [abs_le] at hp hq
  omega

theorem regular_bounds {first : Bool} (a : regular u first x y) :
    -20*u ≤ y ∧ y ≤ 16*u ∧ (14*u ≤ y → 10*u ≤ x) ∧
      (y ≤ -14*u → (x ≤ -10*u ∧ -16*u ≤ y) ∨ x = 0) ∧
      (10*u ≤ y → 10*u ≤ x) := by
  unfold regular wing at a
  omega

theorem middle_bounds (a : middle u x y) : -8*u ≤ y ∧ y ≤ 8*u := by
  unfold middle branch at a
  omega

theorem even_sep (up : 0 < u) {first : Bool}
    (a : regular u first x (y-32*u*i)) (b : regular u first z (w-32*u*j))
    (dx : |x-z| < u) (dy : |y-w| < u) : i = j := by
  have := gap up i j
  rw [abs_lt] at dx dy
  have hp := regular_bounds a
  have hq := regular_bounds b
  omega

theorem odd_sep (up : 0 < u)
    (a : middle u x (y-(32*u*i+16*u))) (b : middle u z (w-(32*u*j+16*u)))
    (dy : |y-w| < u) : i = j := by
  have := gap up i j
  rw [abs_lt] at dy
  have hp := middle_bounds a
  have hq := middle_bounds b
  omega

theorem parity_local (_up : 0 < u)
    (a : regular u false x y) (b : middle u z w)
    (dx : |x-z| < u) (dy : |y-(w+16*u)| < u ∨ |y-(w-16*u)| < u) : False := by
  simp only [abs_lt] at dx dy
  simp [regular,wing] at a
  unfold middle branch at b
  omega

theorem parity_sep (up : 0 < u)
    (a : regular u false x (y-32*u*i)) (b : middle u z (w-(32*u*j+16*u)))
    (dx : |x-z| < u) (dy : |y-w| < u) : False := by
  have := gap up i j
  have hp := regular_bounds a
  have hq := middle_bounds b
  apply parity_local up a b dx
  simp only [abs_lt] at dy ⊢
  omega

theorem apart (up : 0 < u) {v t : Node}
    (a : v.foot u p) (b : t.foot u q) (h : near u p q) : v = t := by
  have same := same_col up a b h
  have dx : |(p.1-32*u*v.col)-(q.1-32*u*t.col)| < u := by
    rw [same,sub_sub_sub_cancel_right]
    exact h.1
  cases v <;> cases t <;> simp only [Node.foot,Node.Y,Node.col] at same a b dx
  · subst_vars
    rw [even_sep up a b dx h.2]
  · subst_vars
    simp only [Nat.succ_ne_zero,decide_false] at a
    exact (parity_sep up a b dx h.2).elim
  · subst_vars
    simp only [Nat.succ_ne_zero,decide_false] at b
    exact (parity_sep up b a (by rwa [abs_sub_comm]) (by rw [abs_sub_comm]; exact h.2)).elim
  · rw [Nat.add_right_cancel same,odd_sep up a b h.2]

end VertexDecision.Trace
