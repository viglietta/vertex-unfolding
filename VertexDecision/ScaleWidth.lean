import VertexDecision.ProjectionWidth

namespace VertexDecision.Dyadic
open DiskSection.Alg

def checks (n c : ℕ) (B : ℚ) :=
  let L := Q.read ((2:ℚ)^(n+5))
  let ρ := Q.read (tol (3*n+6))
  let r := Q.read 2*Q.read c*(Q.read 4*L)
  let M := Q.read (scale n c B).M
  (Q.read 480*r/(Q.read 6*ρ),Q.read 8*(Q.read B+Q.read 4*L),
    Q.read 2*M*r,(Q.read 1/(Q.read 1000*M))/Q.read 32)

theorem checks_scale (n c : ℕ) (B : ℚ) :
    let s := scale n c B
    let q := checks n c B
    s.M = max 10000 q.1.val ∧ s.t = max q.2.1.val q.2.2.1.val ∧
      s.ε = min s.ρ (min (1/16) q.2.2.2.val) := ⟨rfl,rfl,rfl⟩

def checkPeak (n c : ℕ) (B : ℚ) :=
  let q := checks n c B
  max q.1.peak (max q.2.1.peak (max q.2.2.1.peak q.2.2.2.peak))

theorem checkPeak_le {n c b : ℕ} {B : ℚ} (h : SmallRat b (B:ℝ))
    (p : SmallRat b ((scale n c B).M:ℝ)) :
    checkPeak n c B ≤ 2^(15*(b+3*n+c+22)) := by
  let j := b+3*n+c+6
  have z : b ≤ j := by unfold j;omega
  have l : SmallRat j ((2^(n+5):ℚ):ℝ) := by
    rw [Rat.cast_pow,Rat.cast_ofNat]
    exact (SmallRat.power _).mono (by unfold j;omega)
  have a : SmallRat j ((c:ℚ):ℝ) := by
    rw [Rat.cast_natCast];exact (SmallRat.count _).mono (by unfold j;omega)
  have t : Sized j (Q.read 2) := by simpa using (Sized.nat 2 (n:=j) (by decide))
  have f : Sized j (Q.read 4) := by simpa using (Sized.nat 4 (n:=j) (by decide))
  have v : Sized j (Q.read 6) := by simpa using (Sized.nat 6 (n:=j) (by decide))
  have e : Sized j (Q.read 8) := by simpa using (Sized.nat 8 (n:=j) (by decide))
  have y : Sized j (Q.read 32) := by simpa using (Sized.nat 32 (n:=j) (by decide))
  have r : Sized j (Q.read 480) := by simpa using (Sized.nat 480 (n:=j) (by decide))
  have m : Sized j (Q.read 1000) := by simpa using (Sized.nat 1000 (n:=j) (by decide))
  have L := f.mul (Sized.leaf l)
  have q := (t.mul (Sized.leaf a)).mul L
  have o := Sized.leaf ((tol_bits (3*n+6)).mono (show 3*n+6 ≤ j by unfold j;omega))
  have M := Sized.leaf (p.mono z)
  have one := (r.mul q).div (v.mul o)
  have two := e.mul ((Sized.leaf (h.mono z)).add L)
  have three := (t.mul M).mul q
  have four := (Sized.one.div (m.mul M)).div y
  rw [show b+3*n+c+22 = j+16 by unfold j;omega]
  exact max_le (sized_le one (Nat.le_of_ble_eq_true rfl))
    (max_le (sized_le two (Nat.le_of_ble_eq_true rfl))
      (max_le (sized_le three (Nat.le_of_ble_eq_true rfl))
        (sized_le four (Nat.le_of_ble_eq_true rfl))))

end VertexDecision.Dyadic
