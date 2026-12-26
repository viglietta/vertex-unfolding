import Blooming.Solid

namespace Bloom.Search
open Spatial
variable {n : Nat}

abbrev Face (n : Nat) := Fin (n+1)
abbrev Param (n : Nat) := (Face n × Fin 3) ⊕ Face n ⊕ (Fin n × Fin 3)
abbrev Key (n : Nat) := Unit ⊕ Face n ⊕ (Bool × Bool × Face n × Fin 3)
abbrev Table (n : Nat) := Param n → ℚ
abbrev Env (n : Nat) := Key n → ℝ

structure Packet (n : Nat) where
  data : Table n
  tree : Tree n

inductive Term (n : Nat) where
  | zero | one
  | param (p : Param n)
  | var (k : Key n)
  | add (a b : Term n)
  | sub (a b : Term n)
  | mul (a b : Term n)

inductive Cmp where | eq | lt | le

structure Atom (n : Nat) where
  cmp : Cmp
  lhs : Term n
  rhs : Term n

abbrev Block (n : Nat) := List (Atom n)
abbrev Triple (n : Nat) := Term n × Term n × Term n

def normal (f : Face n) : Triple n :=
  (.param (.inl (f,0)), .param (.inl (f,1)), .param (.inl (f,2)))
def offset (f : Face n) : Term n := .param (.inr (.inl f))
def pin (i : Fin n) : Triple n :=
  (.param (.inr (.inr (i,0))), .param (.inr (.inr (i,1))), .param (.inr (.inr (i,2))))
def clock (n : Nat) : Term n := .var (.inl ())
def factor (f : Face n) : Term n := .var (.inr (.inl f))
def localPt (during side : Bool) (f : Face n) : Triple n :=
  (.var (.inr (.inr (during,side,f,0))), .var (.inr (.inr (during,side,f,1))),
    .var (.inr (.inr (during,side,f,2))))

def plus (x y : Triple n) : Triple n :=
  (.add x.1 y.1,.add x.2.1 y.2.1,.add x.2.2 y.2.2)
def minus (x y : Triple n) : Triple n :=
  (.sub x.1 y.1,.sub x.2.1 y.2.1,.sub x.2.2 y.2.2)
def scale (t : Term n) (x : Triple n) : Triple n :=
  (.mul t x.1,.mul t x.2.1,.mul t x.2.2)
def inner (x y : Triple n) : Term n :=
  .add (.add (.mul x.1 y.1) (.mul x.2.1 y.2.1)) (.mul x.2.2 y.2.2)
def wedge (x y : Triple n) : Triple n :=
  (.sub (.mul x.2.1 y.2.2) (.mul x.2.2 y.2.1),
   .sub (.mul x.2.2 y.1) (.mul x.1 y.2.2),
   .sub (.mul x.1 y.2.1) (.mul x.2.1 y.1))
def unitForm (f : Face n) := scale (factor f) (normal f)
def unitOffset (f : Face n) := Term.mul (factor f) (offset f)

def equal (x y : Triple n) : Block n :=
  [⟨.eq,x.1,y.1⟩, ⟨.eq,x.2.1,y.2.1⟩, ⟨.eq,x.2.2,y.2.2⟩]
def every {m : Nat} (b : Fin m → Block n) := (List.finRange m).flatMap b
def both (b : Bool → Block n) := b false ++ b true

noncomputable section

def eval (d : Table n) (v : Env n) : Term n → ℝ
  | .zero => 0
  | .one => 1
  | .param p => d p
  | .var k => v k
  | .add a b => eval d v a + eval d v b
  | .sub a b => eval d v a - eval d v b
  | .mul a b => eval d v a * eval d v b

def vec (d : Table n) (v : Env n) (x : Triple n) : V :=
  (eval d v x.1,eval d v x.2.1,eval d v x.2.2)

def Cmp.holds : Cmp → ℝ → ℝ → Prop
  | .eq => Eq
  | .lt => (· < ·)
  | .le => (· ≤ ·)

def Holds (d : Table n) (v : Env n) (b : Block n) : Prop :=
  ∀ a ∈ b, a.cmp.holds (eval d v a.lhs) (eval d v a.rhs)

def Feasible (d : Table n) (b : Block n) := ∃ v, Holds d v b

def fromTable (d : Table n) (f : Face n) : V :=
  (d (.inl (f,0)), d (.inl (f,1)), d (.inl (f,2)))
def fromOffset (d : Table n) (f : Face n) : ℝ := d (.inr (.inl f))
def fromPin (d : Table n) (i : Fin n) : V :=
  (d (.inr (.inr (i,0))), d (.inr (.inr (i,1))), d (.inr (.inr (i,2))))

structure Represents (r : Packet n) (D : Solid n) : Prop where
  tree : r.tree = D.tree
  pin : ∀ i, fromPin r.data i = D.pin i
  form : ∀ f, ∃ k : ℝ, 0 < k ∧ k • fromTable r.data f = D.plane f ∧
    k * fromOffset r.data f = D.offset f

abbrev Positions (n : Nat) := Bool → Bool → Face n → V
def put (t : ℝ) (k : Face n → ℝ) (p : Positions n) : Env n
  | .inl _ => t
  | .inr (.inl f) => k f
  | .inr (.inr (b,l,f,i)) =>
    if i = 0 then (p b l f).1 else if i = 1 then (p b l f).2.1 else (p b l f).2.2

variable (d : Table n) (v : Env n)
def positions : Positions n := fun b l f => vec d v (localPt b l f)

theorem positions_put (t : ℝ) (k : Face n → ℝ) (p : Positions n) :
    positions d (put t k p) = p := rfl

@[simp] theorem vec_plus (x y : Triple n) : vec d v (plus x y) = vec d v x + vec d v y := rfl
@[simp] theorem vec_minus (x y : Triple n) : vec d v (minus x y) = vec d v x - vec d v y := rfl
@[simp] theorem vec_scale (r : Term n) (x : Triple n) :
    vec d v (scale r x) = eval d v r • vec d v x := rfl
@[simp] theorem eval_inner (x y : Triple n) :
    eval d v (inner x y) = dot (vec d v x) (vec d v y) := rfl
@[simp] theorem vec_wedge (x y : Triple n) :
    vec d v (wedge x y) = cross (vec d v x) (vec d v y) := rfl

theorem append (b c : Block n) :
    Holds d v (b ++ c) ↔ Holds d v b ∧ Holds d v c := by
  simp only [Holds,List.forall_mem_append]

theorem singleton (a : Atom n) :
    Holds d v [a] ↔ a.cmp.holds (eval d v a.lhs) (eval d v a.rhs) := by simp [Holds]

theorem all_iff {m : Nat} (b : Fin m → Block n) :
    Holds d v (every b) ↔ ∀ i, Holds d v (b i) := by
  simp [Holds,every,List.mem_flatMap]
  grind

theorem both_iff (b : Bool → Block n) :
    Holds d v (both b) ↔ ∀ i, Holds d v (b i) := by
  rw [both,append]
  simp [Bool.forall_bool]

theorem equal_iff (x y : Triple n) :
    Holds d v (equal x y) ↔ vec d v x = vec d v y := by
  simp [Holds,equal,Cmp.holds,vec]

end
end Bloom.Search
