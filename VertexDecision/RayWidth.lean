import VertexDecision.ExprWidth

namespace VertexDecision.Dyadic
open Cap Cap.Plates

variable {R : Type} {k n : ℕ}

def markPeak (i : Fin k) (m : ℕ) (x : ℚ) :=
  let y := x*2^m
  max (width y) (max ⌊y⌋.natAbs (max (⌊y⌋*2^k).natAbs
    (max (tag i m x).natAbs (width (mark i m x)))))

theorem markPeak_le (i : Fin k) (m : ℕ) {x : ℚ} (h : SmallRat n (x:ℝ)) :
    markPeak i m x ≤ 2^(n+2*m+2*k+1) := by
  have p : SmallRat (n+m) ((x*2^m:ℚ):ℝ) := by
    rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
    exact h.mul (SmallRat.power m)
  have a : (⌊x*2^m⌋*2^k).natAbs ≤ 2^(n+m+k) := by
    rw [Int.natAbs_mul,Int.natAbs_pow,pow_add]
    exact Nat.mul_le_mul_right _ (signed_le p)
  have b : (tag i m x).natAbs ≤ 2^(n+m+k+1) := by
    rw [tag,pow_succ,mul_two]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add a ?_)
    rw [Int.natAbs_natCast]
    exact widen (i.isLt.trans Nat.lt_two_pow_self).le (by omega)
  have e : SmallRat (n+m+k+1) ((tag i m x:ℤ):ℝ) := by
    apply SmallRat.int
    rw [← Int.natCast_natAbs]
    exact_mod_cast b
  have q : SmallRat (n+m+k+1+(m+k)) (mark i m x:ℝ) := by
    rw [mark,Rat.cast_div,Rat.cast_pow,Rat.cast_intCast,Rat.cast_ofNat]
    exact e.div (SmallRat.power (m+k))
  exact max_le (widen (width_le p) (by omega)) (max_le (widen (signed_le p) (by omega))
    (max_le (widen a (by omega)) (max_le (widen b (by omega)) (widen (width_le q) (by omega)))))

def shiftPeak (i : Fin k) (n m : ℕ) (x : ℚ) (e : Expr) :=
  let t := e.timed n (3*m+1)
  let y := tol m*t.1
  max (e.peak n (3*m+1)) (max (width y) (max (width (x+y)) (markPeak i (3*m+1) (x+y))))

def shiftBits (k n m L : ℕ) := 2*(L*(n+(3*m+1)+1)+n+8*m+2*k+5)

theorem shiftPeak_le (i : Fin k) (m : ℕ) {x : ℚ} (s : SmallRat n (x:ℝ))
    {e : Expr} (h : e.ready n) {L : ℕ} (p : e.cost 1 1+e.allowance 1 ≤ L) :
    shiftPeak i n m x e ≤ 2^shiftBits k n m L := by
  have r := Nat.mul_le_mul_right (n+(3*m+1)+1) p
  rw [add_mul] at r
  have b := (e.allowance_linear n).trans (Nat.mul_le_mul_left _ (show n+1 ≤ n+(3*m+1)+1 by omega))
  have a := e.cost_linear n (3*m+1)
  have q : SmallRat (m+e.cost n (3*m+1)) ((tol m*(e.timed n (3*m+1)).1:ℚ):ℝ) := by
    rw [Rat.cast_mul,tol_cast]
    exact (SmallRat.power m).inv.mul (Expr.timed_size h _)
  have z : SmallRat (n+(m+e.cost n (3*m+1))+1)
      ((x+tol m*(e.timed n (3*m+1)).1:ℚ):ℝ) := by
    rw [Rat.cast_add];exact s.add q
  unfold shiftBits
  exact max_le (widen (Expr.peak_le h _) (by omega)) (max_le (widen (width_le q) (by omega))
    (max_le (widen (width_le z) (by omega)) (widen (markPeak_le _ _ z) (by omega))))

theorem Expr.blank_allowance (e : Expr) (n : ℕ) : e.blank.allowance n = e.allowance n := by
  induction e <;> simp_all [Expr.blank,Expr.allowance,Expr.blank_rank]

def sizePair (p : Pair) :=
  p.1.cost 1 1+p.1.allowance 1 + (p.2.cost 1 1+p.2.allowance 1)

def rayWidth : ℕ := ∑ i : Fin 4, sizePair (template i)

theorem rayWidth_bound (a b c : R → R) (p : R → ℚ × ℚ) (v : Belt R) :
    sizePair (ray a b c p v) ≤ rayWidth := by
  refine le_trans (b:=sizePair (template v.2)) ?_ ?_
  · rw [← template_eq a b c p v]
    simp only [sizePair,Expr.blank_cost,Expr.blank_allowance,le_refl]
  exact Finset.single_le_sum (f:=fun i => sizePair (template i))
    (fun i _ => Nat.zero_le _) (Finset.mem_univ v.2)

namespace Layout

def targetPeak (g : Layout R k) (n : ℕ) (v : Belt R) :=
  let t := ray g.along g.back g.twin g.xy v
  let p := g.xy (if v.2=0 then v.1 else g.along v.1)
  max (shiftPeak (g.index v) (2*n+1) (Jet.bits n) p.1 t.1)
    (shiftPeak (g.index v) (2*n+1) (Jet.bits n) p.2 t.2)

theorem targetPeak_le {U K : Type} {A : Pins U K R} {X pos}
    {g : Layout R k} (h : g.Valid A X pos) (x : ∀ i, SmallRat2 (2*n+1) (X i))
    (v : Belt R) : g.targetPeak n v ≤ 2^shiftBits k (2*n+1) (Jet.bits n) rayWidth := by
  have q := ray_models (A:=A) (p:=g.xy) x h.site v
  have p (i) : SmallRat2 (2*n+1) (realPair (g.xy i)) := by
    rw [← h.site];exact x _
  have a := rayWidth_bound A.along A.along.symm A.plates.twin g.xy v
  simp only [targetPeak,h.next,h.prev,h.pair]
  exact max_le (shiftPeak_le _ _ (p _).1 q.valid.1 ((Nat.le_add_right _ _).trans a))
    (shiftPeak_le _ _ (p _).2 q.valid.2 ((Nat.le_add_left _ _).trans a))

end Layout
end VertexDecision.Dyadic
