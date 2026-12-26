import Bloom.DigitsGate
import Bloom.DigitsExpr

namespace Bloom.Digits.Expr
open Logic (Word)
variable {m g : Nat}

def input : Sum (Fin m) (Fin m) → Var m g
  | .inl i => .inl i
  | .inr j => .inr (.inl j)

def rows (r : Nat → Var m g) (k : Nat) : Expr m → CNF m g
  | .const b => unit (r k) b
  | .leaf i => gate (fun u _ => u) (input i) (input i) (r k)
  | .neg p => gate (fun u _ => !u) (r (k+1)) (r (k+1)) (r k) ++ rows r (k+1) p
  | .conj p q =>
    gate (· && ·) (r (k+1)) (r (k+1+p.nodes)) (r k) ++
      (rows r (k+1) p ++ rows r (k+1+p.nodes) q)
  | .disj p q =>
    gate (· || ·) (r (k+1)) (r (k+1+p.nodes)) (r k) ++
      (rows r (k+1) p ++ rows r (k+1+p.nodes) q)

theorem rows_short (r : Nat → Var m g) (k : Nat) (p : Expr m) : Short (rows r k p) := by
  induction p generalizing k with
  | const b => exact short_unit _ _
  | leaf i => exact short_gate _ _ _ _
  | neg p ih => exact short_append (short_gate _ _ _ _) (ih _)
  | conj p q hp hq | disj p q hp hq =>
    exact short_append (short_gate _ _ _ _) (short_append (hp _) (hq _))

theorem rows_size (r : Nat → Var m g) (k : Nat) (p : Expr m) :
    (rows r k p).length ≤ 4*p.nodes := by
  induction p generalizing k with
  | const b => exact (show 1 ≤ 4 by decide)
  | leaf i => exact Nat.le_refl 4
  | neg p ih =>
    rw [rows,List.length_append,gate_length,nodes]
    specialize ih (k+1)
    omega
  | conj p q hp hq | disj p q hp hq =>
    rw [rows,List.length_append,List.length_append,gate_length,nodes]
    specialize hp (k+1)
    specialize hq (k+1+p.nodes)
    omega

theorem computes (r : Nat → Var m g) (k : Nat) (p : Expr m)
    (x y : Word m) (z : Word g) (ok : Models (rows r k p) (assignment x y z)) :
    assignment x y z (r k) = eval x y p := by
  induction p generalizing k with
  | const b => exact (models_unit ..).mp ok
  | leaf i =>
    have eq := (models_gate ..).mp ok
    cases i <;> exact eq
  | neg p ih =>
    rw [rows,models_append,models_gate] at ok
    rw [ok.1,ih _ ok.2,eval]
  | conj p q hp hq | disj p q hp hq =>
    rw [rows,models_append,models_append,models_gate] at ok
    rw [ok.1,hp _ ok.2.1,hq _ ok.2.2,eval]

def values (x y : Word m) : Expr m → List Bool
  | .const b => [b]
  | .leaf i => [eval x y (.leaf i)]
  | .neg p => eval x y (.neg p) :: values x y p
  | .conj p q => eval x y (.conj p q) :: (values x y p ++ values x y q)
  | .disj p q => eval x y (.disj p q) :: (values x y p ++ values x y q)

theorem values_length (x y : Word m) (p : Expr m) : (values x y p).length = p.nodes := by
  induction p <;> simp_all [nodes,values] <;> omega

def Fits (a : Nat → Bool) (k : Nat) (vs : List Bool) : Prop :=
  ∀ j b, vs[j]? = some b → a (k+j) = b

theorem Fits.first {a : Nat → Bool} {k : Nat} {vs : List Bool} {b : Bool}
    (h : Fits a k (b :: vs)) : a k = b := h 0 b rfl

theorem Fits.rest {a : Nat → Bool} {k : Nat} {vs : List Bool} {b : Bool}
    (h : Fits a k (b :: vs)) : Fits a (k+1) vs := by
  intro j t eq
  rw [show k+1+j = k+(j+1) by omega]
  exact h (j+1) t (by rw [List.getElem?_cons_succ,eq])

theorem Fits.split {a : Nat → Bool} {k : Nat} {vs ws : List Bool}
    (h : Fits a k (vs ++ ws)) : Fits a k vs ∧ Fits a (k+vs.length) ws := by
  constructor
  · intro j b eq
    have le : j < vs.length := (List.getElem?_eq_some_iff.mp eq).choose
    exact h j b (by rw [List.getElem?_append_left le,eq])
  · intro j b eq
    rw [Nat.add_assoc]
    apply h
    rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,eq]

theorem Fits.root {a : Nat → Bool} {k : Nat} {x y : Word m} {p : Expr m}
    (h : Fits a k (values x y p)) : a k = eval x y p := by
  cases p <;> rw [values] at h <;> exact h.first

theorem realizes (r : Nat → Var m g) (k : Nat) (p : Expr m)
    (x y : Word m) (z : Word g)
    (fits : Fits (fun n => assignment x y z (r n)) k (values x y p)) :
    Models (rows r k p) (assignment x y z) := by
  induction p generalizing k with
  | const b => exact (models_unit ..).mpr fits.root
  | leaf i =>
    rw [rows,models_gate]
    have eq := fits.root
    cases i <;> exact eq
  | neg p ih =>
    have eq := fits.root
    rw [values] at fits
    rw [rows,models_append,models_gate]
    refine ⟨?_,ih _ fits.rest⟩
    have sub := fits.rest.root
    rw [eq,sub,eval]
  | conj p q hp hq | disj p q hp hq =>
    have eq := fits.root
    rw [values] at fits
    obtain ⟨left,right⟩ := fits.rest.split
    rw [values_length] at right
    rw [rows,models_append,models_gate,models_append]
    refine ⟨?_,hp _ left,hq _ right⟩
    have a := left.root
    have b := right.root
    rw [eq,a,b,eval]

def wire (p : Expr m) (k : Nat) : Var m p.nodes :=
  .inr (.inr (if h : k < p.nodes then ⟨k,h⟩ else ⟨0,p.nodes_pos⟩))

def witness (p : Expr m) (x y : Word m) : Word p.nodes :=
  fun i => (values x y p).getD i.val false

theorem fits_witness (p : Expr m) (x y : Word m) :
    Fits (fun n => assignment x y (p.witness x y) (p.wire n)) 0 (values x y p) := by
  intro i b eq
  have le : i < (values x y p).length := (List.getElem?_eq_some_iff.mp eq).choose
  rw [values_length] at le
  simp only [Nat.zero_add,wire,dite_eq_left le]
  change (values x y p).getD i false = b
  rw [List.getD,eq]; rfl

def cnf (p : Expr m) : CNF m p.nodes := unit (p.wire 0) true ++ rows p.wire 0 p

theorem short (p : Expr m) : Short p.cnf :=
  short_append (short_unit _ _) (rows_short _ _ _)

theorem cnf_size (p : Expr m) : p.cnf.length ≤ 1 + 4*p.nodes := by
  rw [cnf,List.length_append]
  exact Nat.add_le_add_left (rows_size _ _ _) _

theorem correct (p : Expr m) (x y : Word m) :
    Edge p.cnf x y ↔ eval x y p = true := by
  constructor
  · rintro ⟨z,h⟩
    rw [cnf,models_append,models_unit] at h
    exact (computes _ _ _ _ _ _ h.2).symm.trans h.1
  · intro yes
    have fit := fits_witness p x y
    refine ⟨p.witness x y,?_⟩
    rw [cnf,models_append,models_unit]
    exact ⟨fit.root.trans yes,realizes _ _ _ _ _ _ fit⟩

end Bloom.Digits.Expr
