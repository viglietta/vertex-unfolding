import VertexDecision.TrialReduce

namespace VertexDecision.DiskSection.Alg

open Flare
variable {n m : ℕ}

def Sized (n : ℕ) (x : Q) :=
  SmallRat (x.cost*(n+16)) x.real ∧ x.prev ≤ 2^(x.cost*(n+16))

namespace Sized
variable {x y : Q}

theorem leaf {r : ℚ} (a : SmallRat n (r:ℝ)) : Sized n (Q.read r) :=
  ⟨a.mono (by rw [read_cost,one_mul]; omega),Nat.zero_le _⟩

theorem mono (h : Sized n x) (e : n ≤ m) : Sized m x := by
  have p := Nat.mul_le_mul_left x.cost (Nat.add_le_add_right e 16)
  exact ⟨h.1.mono p,h.2.trans (Nat.pow_le_pow_right (by decide) p)⟩

theorem peak (h : Sized n x) : x.peak ≤ 2^(x.cost*(n+16)) := by
  have e := canon_bound (r := x.val) h.1
  have u : |x.val.num| ≤ 2^(x.cost*(n+16)) := e.1
  rw [← Int.natCast_natAbs] at u
  exact max_le h.2 (max_le (by exact_mod_cast u) e.2)

theorem pair (a : Sized n x) (b : Sized n y) :
    max x.peak y.peak ≤ 2^((x.cost+y.cost+1)*(n+16)) :=
  max_le (a.peak.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by omega)))) (b.peak.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by omega))))

theorem add (a : Sized n x) (b : Sized n y) : Sized n (x+y) := by
  refine ⟨?_,a.pair b⟩
  rw [Q.add,add_cost,Nat.add_mul,Nat.add_mul,one_mul]
  exact (a.1.add b.1).mono (by omega)

theorem sub (a : Sized n x) (b : Sized n y) : Sized n (x-y) := by
  refine ⟨?_,a.pair b⟩
  rw [Q.sub,sub_cost,Nat.add_mul,Nat.add_mul,one_mul]
  exact (a.1.sub b.1).mono (by omega)

theorem mul (a : Sized n x) (b : Sized n y) : Sized n (x*y) := by
  refine ⟨?_,a.pair b⟩
  rw [Q.mul,mul_cost,Nat.add_mul,Nat.add_mul,one_mul]
  exact (a.1.mul b.1).mono (by omega)

theorem div (a : Sized n x) (b : Sized n y) : Sized n (x/y) := by
  refine ⟨?_,a.pair b⟩
  rw [Q.div,div_cost,Nat.add_mul,Nat.add_mul,one_mul]
  exact (a.1.div b.1).mono (by omega)

theorem nat (v : ℕ) (h : v ≤ 2^15) : Sized n (Q.read v) := by
  refine ⟨?_,Nat.zero_le _⟩
  rw [Q.reading,Rat.cast_natCast,read_cost,one_mul]
  exact (SmallRat.nat v h).mono (by omega)

theorem int (v : ℤ) (h : |v| ≤ 2^15) : Sized n (Q.read v) := by
  refine ⟨?_,Nat.zero_le _⟩
  rw [Q.reading,Rat.cast_intCast,read_cost,one_mul]
  exact (SmallRat.int v h).mono (by omega)

theorem zero : Sized n (Q.read 0) := leaf (by rw [Rat.cast_zero]; exact SmallRat.zero _)
theorem one : Sized n (Q.read 1) := leaf (by rw [Rat.cast_one]; exact SmallRat.one _)

end Sized

def Sized3 (n : ℕ) (x : T) := Sized n x.1 ∧ Sized n x.2.1 ∧ Sized n x.2.2

namespace Sized3
variable {x y z : T}

theorem leaf {p : P} (a : SmallRat3 n (embed p)) : Sized3 n (read p) :=
  ⟨Sized.leaf a.1,Sized.leaf a.2.1,Sized.leaf a.2.2⟩

theorem orient (a : Sized3 n x) (b : Sized3 n y) (c : Sized3 n z) :
    Sized n (Alg.orient x y z) :=
  ((b.1.sub a.1).mul (c.2.1.sub a.2.1)).sub ((b.2.1.sub a.2.1).mul (c.1.sub a.1))

theorem rise (a : Sized3 n x) (b : Sized3 n y) (c : Sized3 n z) :
    Sized n (Alg.rise x y z) :=
  ((b.1.sub a.1).mul (c.2.2.sub a.2.2)).sub ((b.2.2.sub a.2.2).mul (c.1.sub a.1))

theorem grad {p : Fin 3 → P} (a : ∀ i, SmallRat3 n (embed (p i))) :
    Sized n (Alg.grad p).1 ∧ Sized n (Alg.grad p).2 := by
  let v (i) := leaf (a i)
  have d := (v 0).orient (v 1) (v 2)
  exact ⟨((((v 1).2.2.sub (v 0).2.2).mul ((v 2).2.1.sub (v 0).2.1)).sub
    (((v 1).2.1.sub (v 0).2.1).mul ((v 2).2.2.sub (v 0).2.2))).div d,
    ((v 0).rise (v 1) (v 2)).div d⟩

theorem atLevel (a : Sized3 n x) {t v w : Q} (u : Sized n t) (b : Sized n v)
    (c : Sized n w) {g : Q × Q} (d : Sized n g.1 ∧ Sized n g.2) :
    Sized3 n (Frame.atLevel x t v w g) :=
  ⟨a.1.add (u.mul b),a.2.1.add (u.mul c),
    a.2.2.add (u.mul ((Sized.one.add (d.1.mul b)).add (d.2.mul c)))⟩

theorem peak (a : Sized3 n x) (h : expense x ≤ m) :
    max x.1.peak (max x.2.1.peak x.2.2.peak) ≤ 2^(m*(n+16)) := by
  unfold expense at h
  exact max_le (a.1.peak.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))))
    (max_le (a.2.1.peak.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega)))) (a.2.2.peak.trans (Nat.pow_le_pow_right
        (by decide) (Nat.mul_le_mul_right _ (by omega)))))

end Sized3
end VertexDecision.DiskSection.Alg
