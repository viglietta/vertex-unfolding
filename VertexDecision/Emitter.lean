import VertexDecision.Upper

namespace VertexDecision.Emitter
open ETR

structure Input (F V : Type) where
  faces : List F
  row : F → List V
  coord : V → Point
  root : F
  seed : V

structure State (F V : Type) where
  f : F
  h : F
  i : V
  j : V

variable {F V : Type}

def Input.start (p : Input F V) : State F V := ⟨p.root,p.root,p.seed,p.seed⟩

def State.face (s : State F V) (b : Bool) := if b then s.h else s.f
def State.node (s : State F V) (b : Bool) := if b then s.j else s.i
def State.setF (s : State F V) (b : Bool) (x : F) :=
  if b then {s with h := x} else {s with f := x}
def State.setV (s : State F V) (b : Bool) (x : V) :=
  if b then {s with j := x} else {s with i := x}

inductive Atom
  | zero
  | coord (node : Bool) (axis : Fin 3)
  | xy (face node axis : Bool)
  | rank (face : Bool)
  | line (axis : Fin 3)

def axis (p : Point) (k : Fin 3) := if k = 0 then p.1 else if k = 1 then p.2.1 else p.2.2

def Atom.read (p : Input F V) (s : State F V) : Atom → Expr F V
  | .zero => .int 0
  | .coord i k => .int (axis (p.coord (s.node i)) k)
  | .xy f i b => .var (.inl (s.face f,s.node i,b))
  | .rank f => .var (.inr (.inl (s.face f)))
  | .line k => .var (.inr (.inr (s.f,s.h,k)))

inductive Arith
  | atom (a : Atom)
  | add (a b : Arith)
  | sub (a b : Arith)
  | mul (a b : Arith)

def Arith.read (p : Input F V) (s : State F V) : Arith → Expr F V
  | .atom a => a.read p s
  | .add a b => .add (a.read p s) (b.read p s)
  | .sub a b => .sub (a.read p s) (b.read p s)
  | .mul a b => .mul (a.read p s) (b.read p s)

def Arith.steps : Arith → ℕ
  | .atom _ => 6
  | .add a b | .sub a b | .mul a b => a.steps + b.steps + 1

def Arith.degree : Arith → ℕ
  | .atom .zero | .atom (.coord _ _) => 0
  | .atom _ => 1
  | .add a b | .sub a b => max a.degree b.degree
  | .mul a b => a.degree + b.degree

inductive Code
  | same
  | root
  | meet
  | eq (a b : Arith)
  | lt (a b : Arith)
  | le (a b : Arith)
  | and (a b : Code)
  | or (a b : Code)
  | faces (any dest : Bool) (body : Code)
  | row (any src dest : Bool) (body : Code)

abbrev Output (F V : Type) := Test F V × ℕ

def collect {I : Type} (any : Bool) (xs : List I) (f : I → Output F V) : Output F V :=
  xs.foldr (fun i rest =>
    let one := f i
    (if any then one.1.or rest.1 else one.1.and rest.1,one.2+rest.2+3))
      (.const (!any),3)

def Code.run [DecidableEq F] [DecidableEq V] (p : Input F V) : Code → State F V → Output F V
  | .same, s => (.const (decide (s.f = s.h)),4)
  | .root, s => (.const (decide (s.f = p.root)),4)
  | .meet, s => (.const (decide (s.i = s.j)),4)
  | .eq a b, s => (.eq (a.read p s) (b.read p s),a.steps+b.steps+1)
  | .lt a b, s => (.lt (a.read p s) (b.read p s),a.steps+b.steps+1)
  | .le a b, s => (.le (a.read p s) (b.read p s),a.steps+b.steps+1)
  | .and a b, s =>
    let l := a.run p s
    let r := b.run p s
    (.and l.1 r.1,l.2+r.2+1)
  | .or a b, s =>
    let l := a.run p s
    let r := b.run p s
    (.or l.1 r.1,l.2+r.2+1)
  | .faces any dest body, s => collect any p.faces (fun i => body.run p (s.setF dest i))
  | .row any src dest body, s => collect any (p.row (s.face src)) (fun i => body.run p (s.setV dest i))

def Code.cost (faces slots : ℕ) : Code → ℕ
  | .same | .root | .meet => 4
  | .eq a b | .lt a b | .le a b => a.steps+b.steps+1
  | .and a b | .or a b => a.cost faces slots+b.cost faces slots+1
  | .faces _ _ body => (body.cost faces slots+3)*faces+3
  | .row _ _ _ body => (body.cost faces slots+3)*slots+3

def Code.degree : Code → ℕ
  | .same | .root | .meet => 0
  | .eq a b | .lt a b | .le a b => max a.degree b.degree
  | .and a b | .or a b => max a.degree b.degree
  | .faces _ _ body | .row _ _ _ body => body.degree

variable {p : Input F V} {s : State F V} {l : ℕ}

theorem Arith.spec (a : Arith) (h : CoordBound p.coord l) :
    (a.read p s).degree = a.degree ∧ (a.read p s).bounded (l+1) ∧
      (a.read p s).size ≤ a.steps := by
  induction a with
  | atom t =>
    have lt : (2:ℤ)^l < 2^(l+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    cases t with
    | coord i k =>
      refine ⟨rfl,?_,show 1 ≤ 6 by decide⟩
      change |axis _ k| < _
      unfold axis
      split
      · exact (h _).1.trans_lt lt
      · split
        · exact (h _).2.1.trans_lt lt
        · exact (h _).2.2.trans_lt lt
    | zero => exact ⟨rfl,by change |(0:ℤ)| < 2^(l+1); simp,show 1 ≤ 6 by decide⟩
    | _ => exact ⟨rfl,trivial,show 1 ≤ 6 by decide⟩
  | add a b u v | sub a b u v | mul a b u v =>
    refine ⟨?_,⟨u.2.1,v.2.1⟩,Nat.add_le_add_right (Nat.add_le_add u.2.2 v.2.2) 1⟩
    simp only [read,Term.degree,u.1,v.1,degree]

theorem collect_eval {I : Type} (any : Bool) (xs : List I) (f : I → Output F V) :
    (collect any xs f).1 = if any then someOf xs (fun i => (f i).1)
      else allOf xs (fun i => (f i).1) := by
  cases any <;> induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collect,allOf,someOf,List.foldr_cons] at ih ⊢; rw [ih]; simp

end VertexDecision.Emitter
