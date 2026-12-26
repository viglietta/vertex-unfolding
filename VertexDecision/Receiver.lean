import VertexDecision.ReceiverCorner

noncomputable section
namespace VertexDecision.Ten
open Flare Branches
open Narrow (Small)

variable {L r q : ℝ} {t : Turn} {flip : Bool}

def Profile (L r q : ℝ) (flip : Bool) (a b t : Turn) : Prop :=
  MainPin L t ∧
  (if flip then Outside L (2*L) (11/20/L) 0
    (localPoint t.c t.s (corner (2*L) (11/20/L) (3/20+3/5/L) r a))
   else Outside L (2*L) (17/20/L) (-9/20)
    (localPoint t.c t.s (corner (2*L) (17/20/L) (-9/20) r a))) ∧
  Outside L L (11/20/L) 0 (localPoint t.c (-t.s) (corner L (11/20/L) 0 q b))

theorem Profile.receive_test {a b : Turn} (sep : Profile L r q flip a b t) (big : 10000 ≤ L)
    (ha : Small a) (hb : Small b) (pr : 0 < r) (ur : r ≤ 1/20000)
    (pq : 0 < q) (uq : q ≤ 1/20000) : 99/100 ≤ t.c ∧ receive L r q flip a b t := by
  obtain ⟨pin,left,right⟩ := sep
  obtain ⟨c,s⟩ := pin.coarse big
  have lp : 0 < L := by linarith
  have u : 11/20/L ≤ 1/100 := by rw [div_le_iff₀ lp]; linarith
  have v : L*(11/20/L) = 11/20 := by field_simp
  refine ⟨c,?_,?_⟩
  · cases flip
    · have k : 17/20/L ≤ 1/100 := by rw [div_le_iff₀ lp]; linarith
      have l : L*(17/20/L) = 17/20 := by field_simp
      exact corner_level ha big (by linarith) le_rfl pr ur (by positivity) k
        (by linarith) (by linarith) (by norm_num) (by norm_num) c t.unit s left
    have k : 3/5/L ≤ 1/100 := by rw [div_le_iff₀ lp]; linarith
    have j : 0 < 3/5/L := by positivity
    exact corner_level ha big (by linarith) le_rfl pr ur (by positivity) u
      (by linarith) (by linarith) (by norm_num) le_rfl c t.unit s left
  exact corner_level hb big le_rfl (by linarith) pq uq (by positivity) u
    (by linarith) (by linarith) (by norm_num) le_rfl c
    (by rw [neg_sq]; exact t.unit) (by rw [mul_neg,abs_neg]; exact s) right

def Mounted (m : ℕ) (flip : Bool) (t : Turn) : Prop :=
  ∃ (a b : ℕ → Turn) (L r q : ℝ),
    10000 ≤ L ∧ Series a m L r ∧ Series b m L q ∧
    Profile L r q flip (a (m+2)) (b (m+2)) t

theorem Mounted.precise {m : ℕ} (h : Mounted m flip t) :
    flip = false ∧ ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      9 * |(t.c-1)*x + t.s*y| < (1/2 : ℝ) ^ (2 ^ (m+3) : ℕ) := by
  obtain ⟨a,b,L,r,q,big,left,right,sep⟩ := h
  obtain ⟨c,p⟩ := sep.receive_test big left.last right.last left.pos left.cap right.pos right.cap
  exact transmit left right big c p

end VertexDecision.Ten
