import VertexDecision.RayWidth
import VertexDecision.RateClock

namespace VertexDecision.Dyadic
open DiskSection.Alg Cap.WallLine

variable {m n b d w : ℕ} {a : ℚ} {v : Input} {f : Fin m → Input}

def radicand (a : ℚ) (v : Input) : Q :=
  let q := Q.read 2*Q.read a
  q*q/(Q.read v.dx*Q.read v.dx+Q.read v.dy*Q.read v.dy)

theorem radicand_bits (q : SmallRat b (a:ℝ))
    (x : SmallRat2 b ((v.dx:ℝ),(v.dy:ℝ))) :
    SmallRat (6*b+3) ((radicand a v).val:ℝ) := by
  change SmallRat _ (((2*a)*(2*a)/(v.dx*v.dx+v.dy*v.dy):ℚ):ℝ)
  rw [← sq,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_add,Rat.cast_mul,
    Rat.cast_mul]
  exact (((SmallRat.two.mul q).pow 2).div x.sq).mono (by omega)

theorem radicand_peak (q : SmallRat b (a:ℝ))
    (x : SmallRat2 b ((v.dx:ℝ),(v.dy:ℝ))) :
    (radicand a v).peak ≤ 2^(15*(b+16)) := by
  have i := Sized.leaf (r:=v.dx) x.1
  have j := Sized.leaf (r:=v.dy) x.2
  have r : Sized b (radicand a v) := by
    have r : Sized b (Q.read 2) := by simpa using (Sized.nat 2 (n:=b) (by decide))
    have f := r.mul (Sized.leaf q)
    exact (f.mul f).div ((i.mul i).add (j.mul j))
  exact r.peak

def baseQ (b n : ℕ) (a : ℚ) (v : Input) :=
  Q.read (sqrtTrace (6*b+3) (2*n+4) (radicand a v).val).1 +
    Q.read 2*Q.read (tol (2*n+4))

theorem baseQ_eq (q : SmallRat b (a:ℝ)) (x : SmallRat2 b ((v.dx:ℝ),(v.dy:ℝ))) :
    (baseQ b n a v).val = base n a v :=
  baseClock_eq n q x

theorem tol_bits (m : ℕ) : SmallRat m (tol m:ℝ) := by
  rw [tol_cast];exact (SmallRat.power m).inv

theorem baseQ_size (q : SmallRat b (a:ℝ)) (x : SmallRat2 b ((v.dx:ℝ),(v.dy:ℝ))) :
    Sized (6*b+4*n+11) (baseQ b n a v) := by
  have h : SmallRat (6*b+4*n+11)
      ((sqrtTrace (6*b+3) (2*n+4) (radicand a v).val).1:ℝ) := by
    rw [sqrt_value (radicand_bits q x)]
    exact (root_cost (radicand_bits q x) _).mono (by omega)
  have i : Sized (6*b+4*n+11) (Q.read 2) := by
    simpa using (Sized.nat 2 (n:=6*b+4*n+11) (by decide))
  exact (Sized.leaf h).add (i.mul (Sized.leaf ((tol_bits _).mono (by omega))))

def rateWidth (b n m d : ℕ) := 5*(6*b+4*n+11+16)+d+4*m+20

def originQ (n : ℕ) (a : ℚ) (v : Input) (z i : Bool) :=
  Q.read (code 0 z i) * Q.read (base n a v) * Q.read v.dx - Q.read v.drift

def adjustQ (n : ℕ) (a : ℚ) (v : Input) (k : Fin m) (i : Fin (trials m)) :=
  let y := (Q.read i.val+Q.read 1)*Q.read (tol (3*n+3*m+14))
  Q.read (base n a v) + (Q.read 2*Q.read k.val+Q.read 1)*y/Q.read v.dx

theorem adjustQ_eq (n : ℕ) (a : ℚ) (v : Input) (k : Fin m) (i : Fin (trials m)) :
    (adjustQ n a v k i).val = base n a v + delta n v k i := rfl

theorem slope_bits (k : Row m) : SmallRat (4*m+2) ((slope k:ℚ):ℝ) := by
  rw [Rat.cast_intCast]
  apply SmallRat.int
  have h : |slope k| ≤ (↑(4*m+2:ℕ):ℤ) := by
    rcases k with _|⟨i,p,q⟩
    · simp [slope];omega
    have z : 0 ≤ 2*(i.val:ℤ)+1 := by positivity
    cases p <;> cases q <;> simp [slope,Cap.WallLine.code,abs_of_nonneg z,abs_le] <;> omega
  exact h.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=4*m+2)).le)

def speedBits (b n m d : ℕ) := 15*(7*(rateWidth b n m d+16)+16)

structure RateLimits (W b n : ℕ) (a : ℚ) (f : Fin m → Input) : Prop where
  rad : ∀ k, (radicand a (f k)).peak ≤ 2^W
  search : ∀ k, sqrtPeak (6*b+3) (2*n+4) (radicand a (f k)).val ≤ 2^W
  start : ∀ k, (baseQ b n a (f k)).peak ≤ 2^W
  origin : ∀ k z i, (originQ n a (f k) z i).peak ≤ 2^W
  trial : ∀ i j, (affineClock (origins n a f) n i j).peak ≤ 2^W
  finish : ∀ k i, (adjustQ n a (f k) k i).peak ≤ 2^W

theorem rate_limits (n : ℕ) (q : SmallRat b (a:ℝ))
    (x : ∀ k, SmallRat2 b (((f k).dx:ℝ),((f k).dy:ℝ)))
    (y : ∀ k, SmallRat d ((f k).drift:ℝ)) :
    RateLimits (speedBits b n m d) b n a f := by
  let l := rateWidth b n m d
  let j := 7*(l+16)
  let W := speedBits b n m d
  have w : W = 15*(j+16) := rfl
  have lw : l = 5*(6*b+4*n+11+16)+d+4*m+20 := rfl
  have jl : l ≤ j := by unfold j;omega
  have baseSize (k) : SmallRat l (base n a (f k):ℝ) := by
    rw [← baseQ_eq q (x k)]
    have p : SmallRat (5*(6*b+4*n+11+16)) ((baseQ b n a (f k)).val:ℝ) :=
      (baseQ_size q (x k)).1
    exact p.mono (by omega)
  have start (k z i) : Sized l (originQ n a (f k) z i) := by
    have c : Sized l (Q.read (code 0 z i)) := Sized.int _ (by cases z <;> cases i <;> decide)
    exact ((c.mul (Sized.leaf (baseSize k))).mul (Sized.leaf (r:=(f k).dx)
      ((x k).1.mono (by omega)))).sub (Sized.leaf ((y k).mono (by omega)))
  have init (z : Row m) : SmallRat j (origins n a f z:ℝ) := by
    rcases z with _|⟨k,r,s⟩
    · rw [origins,Rat.cast_zero];exact SmallRat.zero _
    exact (start k r s).1
  have test (i : Fin (trials m)) :
      Sized j ((Q.read i.val + Q.read 1)*Q.read (tol (3*n+3*m+14))) := by
    have c : SmallRat j ((i.val:ℚ):ℝ) := by
      rw [Rat.cast_natCast]
      exact (SmallRat.nat _ (i.isLt.le.trans (trials_size _))).mono (by omega)
    exact ((Sized.leaf c).add Sized.one).mul (Sized.leaf ((tol_bits _).mono (by omega)))

  change RateLimits W b n a f
  constructor
  · intro k
    exact widen (radicand_peak q (x k)) (by omega)
  · intro k
    exact widen (sqrtPeak_le (radicand_bits q (x k)) _) (by omega)
  · intro k
    have e : (baseQ b n a (f k)).peak ≤ 2^(5*(6*b+4*n+11+16)) :=
      (baseQ_size q (x k)).peak
    exact widen e (by omega)
  · intro k z i
    have e : (originQ n a (f k) z i).peak ≤ 2^j := (start k z i).peak
    exact widen e (by omega)
  · intro i z
    have c : Sized j (affineClock (origins n a f) n i z) :=
      (Sized.leaf (init z)).add ((Sized.leaf ((slope_bits z).mono (by omega))).mul (test i))
    exact widen (show _ ≤ 2^(9*(j+16)) from c.peak) (by omega)
  · intro k i
    have t : Sized j (Q.read 2) := by simpa using (Sized.nat 2 (n:=j) (by decide))
    have u : SmallRat j ((k.val:ℚ):ℝ) := by
      rw [Rat.cast_natCast]
      exact (SmallRat.count _).mono (by omega)
    have c : Sized j (adjustQ n a (f k) k i) := (Sized.leaf ((baseSize k).mono jl)).add
      ((((t.mul (Sized.leaf u)).add Sized.one).mul (test i)).div
        (Sized.leaf (r:=(f k).dx) ((x k).1.mono (by omega))))
    exact c.peak

end VertexDecision.Dyadic
