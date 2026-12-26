import Bloom.Digits

namespace Bloom.Long
open Logic (Word)
open Digits (Expr)
variable {k m : Nat}

def num : {k : Nat} → Word k → Nat
  | 0, _ => 0
  | k+1, v => (v 0).toNat + 2*num (k := k) (fun i => v i.succ)

def binary : (k : Nat) → Nat → Word k
  | 0, _ => Fin.elim0
  | k+1, n => Fin.cases (decide (n%2 = 1)) (binary k (n/2))

theorem num_binary (k n : Nat) (bound : n < 2^k) : num (binary k n) = n := by
  induction k generalizing n with
  | zero => rw [num]; simp at bound; omega
  | succ k ih =>
    rw [num,binary]
    simp only [Fin.cases_zero,Fin.cases_succ]
    rw [Nat.pow_succ] at bound
    rw [ih _ (by omega)]
    by_cases e : n % 2 = 1 <;> simp [e] <;> omega

theorem num_lt (x : Word k) : num x < 2^k := by
  induction k with
  | zero => rw [num]; decide
  | succ k ih =>
    rw [num,Nat.pow_succ]
    have p := ih (fun i => x i.succ)
    have := (x 0).toNat_le
    omega

@[simp] theorem num_false : num (k := k) (fun _ => false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [num,ih]; rfl

@[simp] theorem num_true : num (k := k) (fun _ => true) + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [num,Nat.pow_succ]; simp only [Bool.toNat_true]; omega

theorem injective {x y : Word k} (h : num x = num y) : x = y := by
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    rw [num,num] at h
    have x0 := (x 0).toNat_le
    have y0 := (y 0).toNat_le
    have e := ih (x := fun i => x i.succ) (y := fun i => y i.succ) (by omega)
    funext i
    refine Fin.cases ?_ (fun j => congrFun e j) i
    cases p : x 0 <;> cases q : y 0 <;> simp [p,q] at * <;> omega

abbrev Wires (k m : Nat) := Fin k → Expr m

def same (x y : Expr m) : Expr m :=
  .disj (.conj x y) (.conj (.neg x) (.neg y))

theorem same_eval (a b : Word m) (x y : Expr m) :
    Expr.eval a b (same x y) = (Expr.eval a b x == Expr.eval a b y) := by
  simp only [same,Expr.eval]
  cases Expr.eval a b x <;> cases Expr.eval a b y <;> rfl

def inc : {k : Nat} → Wires k m → Wires k m → Expr m → Expr m
  | 0, _, _, c => .neg c
  | k+1, x, y, c =>
    .conj (same (same (x 0) (y 0)) (.neg c))
      (inc (k := k) (fun i => x i.succ) (fun i => y i.succ)
        (.conj (x 0) (.neg (y 0))))

def run (a b : Word m) (v : Wires k m) : Word k := fun i => Expr.eval a b (v i)

theorem inc_eval (a b : Word m) (x y : Wires k m) (c : Expr m) :
    Expr.eval a b (inc x y c) = true ↔
      num (run a b y) = num (run a b x) + (Expr.eval a b c).toNat := by
  induction k generalizing c with
  | zero => rw [num,num,inc,Expr.eval]; cases Expr.eval a b c <;> decide
  | succ k ih =>
    rw [inc,Expr.eval,Bool.and_eq_true,ih,same_eval,same_eval,Expr.eval,num,num]
    unfold run
    simp only [Expr.eval]
    cases Expr.eval a b (x 0) <;> cases Expr.eval a b (y 0) <;> cases Expr.eval a b c <;>
      simp <;> omega

def equal : {k : Nat} → Wires k m → Wires k m → Expr m
  | 0, _, _ => .const true
  | k+1, x, y =>
    .conj (same (x 0) (y 0)) (equal (k := k) (fun i => x i.succ) (fun i => y i.succ))

theorem equal_eval (a b : Word m) (x y : Wires k m) :
    Expr.eval a b (equal x y) = true ↔ run a b x = run a b y := by
  induction k with
  | zero => exact ⟨fun _ => funext fun i => Fin.elim0 i,fun _ => rfl⟩
  | succ k ih =>
    rw [equal,Expr.eval,Bool.and_eq_true,ih,same_eval,beq_iff_eq]
    exact ⟨fun ⟨h,r⟩ => funext fun i => Fin.cases h (fun j => congrFun r j) i,
      fun h => ⟨congrFun h 0,funext fun j => congrFun h j.succ⟩⟩

def UnitW (v : Wires k m) := ∀ i, (v i).nodes = 1

theorem same_nodes (x y : Expr m) :
    (same x y).nodes = 5 + 2*x.nodes + 2*y.nodes := by
  simp only [same,Expr.nodes]
  omega

theorem equal_nodes {x y : Wires k m} (hx : UnitW x) (hy : UnitW y) :
    (equal x y).nodes = 10*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [equal,Expr.nodes,same_nodes,hx,hy,
        ih (x := fun i => x i.succ) (y := fun i => y i.succ)
           (fun i => hx _) (fun i => hy _)]
    omega

theorem inc_nodes {x y : Wires k m} (hx : UnitW x) (hy : UnitW y)
    {c : Expr m} (hc : c.nodes ≤ 4) :
    (inc x y c).nodes ≤ 34*k+5 := by
  induction k generalizing c with
  | zero => rw [inc,Expr.nodes]; omega
  | succ k ih =>
    have rest := ih (x := fun i => x i.succ) (y := fun i => y i.succ)
      (fun i => hx _) (fun i => hy _) (c := .conj (x 0) (.neg (y 0)))
      (by simp [Expr.nodes,hx _,hy _])
    rw [inc,Expr.nodes,same_nodes,same_nodes,Expr.nodes,hx,hy]
    omega

theorem inc_nodes_exact {x y : Wires (k+1) m} (hx : UnitW x) (hy : UnitW y) (c : Expr m) :
    (inc x y c).nodes = 34*k + 31 + 2*c.nodes := by
  induction k generalizing c with
  | zero =>
    rw [inc,Expr.nodes,same_nodes,same_nodes,inc,Expr.nodes,Expr.nodes,Expr.nodes,Expr.nodes,hx,hy]
    omega
  | succ k ih =>
    rw [inc,Expr.nodes,same_nodes,same_nodes,
      ih (x := fun i => x i.succ) (y := fun i => y i.succ)
        (fun i => hx _) (fun i => hy _), Expr.nodes,Expr.nodes,Expr.nodes,hx,hy]
    omega

end Bloom.Long
