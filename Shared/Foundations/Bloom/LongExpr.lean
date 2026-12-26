import Bloom.LongPath

namespace Bloom.Long
open Logic (Word)
open Digits (Expr)
variable {k m : Nat}

abbrev Bundle (k : Nat) := Wires (k+2) (k+2)
def left (m : Nat) : Wires m m := fun i => .leaf (.inl i)
def right (m : Nat) : Wires m m := fun i => .leaf (.inr i)
def fixed (x : Word m) : Wires m m := fun i => .const (x i)
def payload (x : Bundle k) : Wires k (k+2) := fun i => x i.succ.succ

def normalE (x : Bundle k) : Expr (k+2) :=
  .conj (.neg (x 0)) (.neg (x (Fin.succ 0)))
def validE (x : Bundle k) : Expr (k+2) :=
  .disj (equal x (fixed (source k))) (.disj (equal x (fixed (target k))) (normalE x))
def nextE (x y : Bundle k) : Expr (k+2) :=
  .disj (.conj (equal x (fixed (source k))) (equal y (fixed (holder (fun _ => false)))))
    (.disj (.conj (equal x (fixed (holder (fun _ => true)))) (equal y (fixed (target k))))
      (.conj (normalE x) (.conj (normalE y) (inc (payload x) (payload y) (.const true)))))
def expr (k : Nat) : Expr (k+2) :=
  let x := left (k+2)
  let y := right (k+2)
  .disj (.conj (equal x y) (validE x)) (.disj (nextE x y) (nextE y x))

theorem normal_eval (a b : V k) (x : Bundle k) :
    Expr.eval a b (normalE x) = true ↔ normal (run a b x) := by
  simp [normalE, normal, Expr.eval, run]

theorem valid_eval (a b : V k) (x : Bundle k) :
    Expr.eval a b (validE x) = true ↔ valid (run a b x) := by
  simp only [validE,Expr.eval,Bool.or_eq_true,equal_eval,normal_eval]
  rfl

theorem next_eval (a b : V k) (x y : Bundle k) :
    Expr.eval a b (nextE x y) = true ↔ Next (run a b x) (run a b y) := by
  simp only [nextE,Expr.eval,Bool.or_eq_true,Bool.and_eq_true,equal_eval,inc_eval,normal_eval]
  rfl

theorem expr_eval (a b : V k) : Expr.eval a b (expr k) = true ↔ Adj a b := by
  simp only [expr,Expr.eval,Bool.or_eq_true,Bool.and_eq_true,equal_eval,valid_eval,next_eval]
  rfl

theorem normal_nodes {x : Bundle k} (hx : UnitW x) : (normalE x).nodes = 5 := by
  unfold normalE
  rw [Expr.nodes, Expr.nodes, Expr.nodes, hx, hx]

theorem fixed_unit (x : Word m) : UnitW (fixed x) := fun _ => rfl

theorem valid_nodes {x : Bundle k} (hx : UnitW x) : (validE x).nodes = 20*(k+2)+9 := by
  simp only [validE, Expr.nodes, equal_nodes hx (fixed_unit _), normal_nodes hx]
  omega

theorem next_nodes {x y : Bundle k} (hx : UnitW x) (hy : UnitW y) :
    (nextE x y).nodes ≤ 40*(k+2)+34*k+25 := by
  have h := inc_nodes (x := payload x) (y := payload y)
    (fun i => hx _) (fun i => hy _) (c := .const true) (by rw [Expr.nodes]; decide)
  simp only [nextE, Expr.nodes, equal_nodes hx (fixed_unit _), equal_nodes hy (fixed_unit _),
    normal_nodes hx, normal_nodes hy]
  omega

theorem expr_nodes (k : Nat) : (expr k).nodes ≤ 178*k+283 := by
  have hx : UnitW (left (k+2)) := fun _ => rfl
  have hy : UnitW (right (k+2)) := fun _ => rfl
  have h := next_nodes hx hy
  have g := next_nodes hy hx
  simp only [expr, Expr.nodes, equal_nodes hx hy, valid_nodes hx]
  omega

theorem next_nodes_exact {x y : Bundle (k+1)} (hx : UnitW x) (hy : UnitW y) :
    (nextE x y).nodes = 40*((k+1)+2)+34*(k+1)+19 := by
  have h := inc_nodes_exact (x := payload x) (y := payload y)
    (fun i => hx _) (fun i => hy _) (.const true)
  rw [Expr.nodes] at h
  simp only [nextE, Expr.nodes, equal_nodes hx (fixed_unit _), equal_nodes hy (fixed_unit _),
    normal_nodes hx, normal_nodes hy]
  omega

theorem gate_count (k : Nat) (pos : 0 < k) : (expr k).nodes = 178*k+271 := by
  cases k with
  | zero => contradiction
  | succ k =>
    have hx : UnitW (left (k+1+2)) := fun _ => rfl
    have hy : UnitW (right (k+1+2)) := fun _ => rfl
    simp only [expr, Expr.nodes, equal_nodes hx hy, valid_nodes hx, next_nodes_exact hx hy,
      next_nodes_exact hy hx]
    omega

abbrev test (k : Nat) := (expr k).test 0 (Fin.succ 0)

theorem graph (k : Nat) : Logic.Graph (test k) Adj (source k) (target k) :=
  (expr k).graph _ _ _ _ _ expr_eval symm (.inl ⟨rfl,.inl rfl⟩)
    (.inl ⟨rfl,.inr (.inl rfl)⟩) rfl rfl unique_source unique_target

end Bloom.Long
