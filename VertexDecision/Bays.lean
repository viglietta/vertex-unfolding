import VertexDecision.Trace

namespace VertexDecision.Trace

inductive Bay
  | lateral (i t : ℕ)
  | low (i j : ℕ)
  | high (i j : ℕ)
  deriving DecidableEq

def Bay.addr : Bay → Pt
  | .lateral i t => (4*(i:ℤ)+2,t)
  | .low i j => (4*(i:ℤ),4*(j:ℤ)+1)
  | .high i j => (4*((i:ℤ)+1),4*(j:ℤ)+3)

def Bay.center (u : ℤ) (b : Bay) := (8*u*b.addr.1,8*u*b.addr.2)

theorem address : Function.Injective Bay.addr := by
  intro a b h
  cases a <;> cases b <;> simp [Bay.addr] at h ⊢ <;> omega

variable {u x y z : ℤ} {i j : ℕ} {p q : Pt}

theorem tick (up : 0 < u) (a b : ℤ) (h : |8*u*a-8*u*b| < 8*u) : a = b := by
  rw [← mul_sub,abs_mul,abs_of_pos (show 0 < 8*u by omega),← mul_one (8*u)] at h
  have h1 : |a-b| < 1 := lt_of_mul_lt_mul_left (by simpa using h) (by omega : 0 ≤ 8*u)
  rw [abs_lt] at h1
  omega

theorem reserved (up : 0 < u) (a b : Bay) (h : near (8*u) (a.center u) (b.center u)) :
    a = b := address (Prod.ext (tick up _ _ h.1) (tick up _ _ h.2))

theorem horizontal_free (up : 0 < u) {v : Node} (a : v.foot u p) (i t : ℕ) :
    ¬ near (4*u) p ((Bay.lateral i t).center u) := by
  intro h
  have e : |p.1-(32*u*i+16*u)| < 4*u := by
    convert h.1 using 2
    simp [Bay.center,Bay.addr]
    ring
  have dx := span v a
  rw [abs_lt] at e
  rw [abs_le] at dx
  have := gap up i v.col
  omega

theorem on_axis {v : Node} (up : 0 < u) (a : v.foot u p)
    (dx : |p.1-32*u*i| < 4*u) :
    v.col = i ∧ -(4*u) ≤ p.2-v.Y u ∧ p.2-v.Y u ≤ 4*u ∨
    v.col = i ∧ i=0 ∧ -(20*u) ≤ p.2-v.Y u ∧ p.2-v.Y u ≤ 4*u := by
  have b := span v a
  rw [abs_le] at b
  rw [abs_lt] at dx
  have k := gap up v.col i
  have e : v.col = i := by omega
  subst i
  clear b k
  simp only [true_and,eq_self]
  cases v <;> simp only [Node.foot,regular,wing,decide_eq_true_eq,middle,branch] at a <;>
    simp only [Node.col] at a dx ⊢ <;> omega

theorem vertical_free (up : 0 < u) {v : Node} (a : v.foot u p) (i j : ℕ)
    (dx : |p.1-32*u*i| < 4*u) :
    ¬ (|p.2-(32*u*j+8*u)| < 4*u ∨
       (0 < i ∧ |p.2-(32*u*j+24*u)| < 4*u)) := by
  have b := on_axis up a dx
  have g := gap up v.row j
  intro h
  simp only [abs_lt] at h
  cases v <;> simp only [Node.Y,Node.row,Node.col] at b g <;> omega

theorem clear (up : 0 < u) {v : Node} (a : v.foot u p) (b : Bay) :
    ¬ near (4*u) p (b.center u) := by
  cases b with
  | lateral i t => exact horizontal_free up a i t
  | low i j =>
    have e : (Bay.low i j).center u = (32*u*i,32*u*j+8*u) := by
      simp [Bay.center,Bay.addr]
      constructor <;> ring
    rw [e]
    exact fun h => vertical_free up a i j h.1 (.inl h.2)
  | high i j =>
    have e : (Bay.high i j).center u = (32*u*((i+1:ℕ):ℤ),32*u*j+24*u) := by
      simp [Bay.center,Bay.addr]
      constructor <;> ring
    rw [e]
    exact fun h => vertical_free up a (i+1) j h.1 (.inr ⟨Nat.succ_pos _,h.2⟩)

end VertexDecision.Trace
