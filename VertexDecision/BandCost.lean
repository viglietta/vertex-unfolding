import VertexDecision.VectorCost
import VertexDecision.TreeSpace

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {n : ℕ}
namespace Ancestry
variable [Fintype U] (P : A.Ancestry)

def level (v : U) := (Finset.univ.filter fun u => P.depth u < P.depth v).card

theorem level_le (v : U) : P.level v ≤ Fintype.card U := Finset.card_le_univ _

theorem earlier {u v : U} (h : P.Child u v) : P.level u < P.level v := by
  have lt := P.increases h
  apply Finset.card_lt_card
  constructor
  · intro x e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp e).2.trans lt⟩
  · intro t
    exact lt_irrefl (P.depth u) (Finset.mem_filter.mp
      (t (Finset.mem_filter.mpr ⟨Finset.mem_univ u,lt⟩))).2

theorem frame_cost {L : ℚ} (h : 0 < L) {k : R → ℚ} (size : SmallRat n (L:ℝ))
    (pos : ∀ x, SmallRat n (k x:ℝ)) (u : U) :
    SmallRat (P.level u*n) ((P.frame L h k u).radius:ℝ) ∧
    SmallRat (P.level u^2*(n+1)) ((P.frame L h k u).mid:ℝ) := by
  generalize e : P.level u = d
  induction d using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    by_cases r : u = P.root
    · rw [frame,dite_eq_left r]
      simpa [Band.one] using And.intro (SmallRat.one (d*n)) (SmallRat.zero (d^2*(n+1)))
    have g : P.Child (P.prev u) u := ⟨r,rfl⟩
    have lt : P.level (P.prev u) < d := e ▸ P.earlier g
    obtain ⟨a,b⟩ := ih _ lt _ rfl
    rw [P.refine_frame L h k g]
    simp only [Band.next,Rat.cast_div,Rat.cast_add,Rat.cast_mul]
    constructor
    · exact (a.div size).mono (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt)
    · apply (b.add (a.mul (pos _))).mono
      apply le_trans _ (Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left lt 2))
      nlinarith

end Ancestry

def frameBits (n r u : ℕ) := (u+1)^2*(n+r+12)

variable [Fintype U] [Fintype R] {B : ℚ} {C N : R → V2}

omit [Fintype U] in
theorem margin_cost (b : SmallRat n (B:ℝ)) :
    SmallRat (n+Fintype.card R+10) (margin R B:ℝ) := by
  simp only [margin,Rat.cast_add,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_natCast]
  have f : SmallRat 3 5 := by simpa using SmallRat.nat 5 (n:=3) (by decide)
  have g : SmallRat 2 4 := by simpa using SmallRat.nat 4 (n:=2) (by decide)
  exact ((b.add f).add (g.mul (SmallRat.count _))).mono (by omega)

omit [Fintype U] in
theorem guide_cost (b : SmallRat n (B:ℝ)) (x : R) :
    SmallRat (n+Fintype.card R+10) (guide C N B x:ℝ) := by
  have m : SmallRat (n+Fintype.card R+10) (height C B x:ℝ) := by
    simp only [height,Rat.cast_add,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_natCast]
    have g : SmallRat 2 4 := by simpa using SmallRat.nat 4 (n:=2) (by decide)
    have t : taller C x ≤ Fintype.card R := Finset.card_le_univ _
    exact ((b.add g).add (g.mul (SmallRat.count _))).mono (by omega)
  unfold guide
  split
  · exact m
  · rw [Rat.cast_neg]; exact m.neg

theorem Ancestry.normal_cost (P : A.Ancestry) (b : SmallRat n (B:ℝ))
    (pos : 0 < margin R B) (u : U) :
    SmallRat2 (frameBits n (Fintype.card R) (Fintype.card U))
      (real2 (P.frame (margin R B) pos (guide C N B) u).normal) := by
  obtain ⟨a,t⟩ := P.frame_cost pos (margin_cost b) (guide_cost (C:=C) (N:=N) b) u
  have lt := P.level_le u
  simp only [frameBits,real2,Band.normal,Rat.cast_sub,Rat.cast_one,SmallRat2]
  constructor
  · exact t.mono (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega))
  · apply (a.sub (SmallRat.one 0)).mono
    have g : P.level u + 1 ≤ (Fintype.card U+1)^2 := by nlinarith
    have m := Nat.mul_le_mul_right (n+Fintype.card R+12) g
    exact le_trans (by nlinarith) m

end VertexDecision.Cap.Pins
