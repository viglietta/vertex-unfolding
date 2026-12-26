import VertexDecision.UniversalJoin
import VertexDecision.UniversalTrunkGrid

namespace VertexDecision.Universal.Wire
open Trace Trace.Build
open VertexDecision.Array (Equation)

def extent : RodKind → ℕ
  | .compare => 48
  | .hinge => 57
  | .bar => 15

def sweep (i : ℕ) : Pt :=
  if i < 34 then (0,45-(i:ℤ)) else
  if i < 36 then ((i:ℤ)-33,12) else
  if i < 45 then (2,47-(i:ℤ)) else
  if i < 47 then (46-(i:ℤ),3) else (0,2)

def fork (up : Bool) (i : ℕ) : Pt :=
  if i ≥ 48 then
    if i < 52 then ((i:ℤ)-47,6) else (4,57-(i:ℤ))
  else if up then
    if i < 40 then (0,45-(i:ℤ)) else
    if i < 42 then (39-(i:ℤ),6) else
    if i < 46 then (-2,47-(i:ℤ)) else ((i:ℤ)-47,2)
  else
    if i < 36 then (0,45-(i:ℤ)) else
    if i < 38 then (35-(i:ℤ),10) else
    if i < 42 then (-2,47-(i:ℤ)) else
    if i < 44 then ((i:ℤ)-43,6) else (0,49-(i:ℤ))

def way (r : RodKind) (b : Bool) (i : ℕ) : Pt :=
  match r with
  | .compare => sweep i
  | .hinge => fork b i
  | .bar => (0,45-(i:ℤ))

def prior (r : RodKind) (b : Bool) (i : ℕ) : ℕ :=
  if r = .hinge ∧ i = 48 then if b then 39 else 43 else i-1

def orig (r : RodKind) (b : Bool) (i : ℕ) : Pt :=
  if i = 0 then (0,46) else way r b (prior r b i)

theorem desc {r : RodKind} {b : Bool} {i : ℕ} (h : i ≠ 0) : prior r b i < i := by
  unfold prior
  split_ifs <;> omega

instance stepDec (a b : Pt) : Decidable (step a b) := by unfold step; infer_instance

theorem walk (r : RodKind) (b : Bool) (i : ℕ) (hi : i < extent r) :
    step (orig r b i) (way r b i) := by
  suffices h : ∀ j : Fin (extent r), step (orig r b j.val) (way r b j.val) from h ⟨i,hi⟩
  cases r <;> cases b <;> decide +kernel

def last (r : RodKind) (key : Bool) : Fin (extent r) := match r with
  | .compare => ⟨47,by decide⟩
  | .bar => ⟨14,by decide⟩
  | .hinge => if key then ⟨56,by decide⟩ else ⟨47,by decide⟩

def goal (r : RodKind) (key : Bool) : Pt :=
  match r with
  | .compare => (0,1)
  | .bar => (0,30)
  | .hinge => if key then (4,0) else (0,1)

theorem last_step (r : RodKind) (b key : Bool) :
    step (way r b (last r key).val) (goal r key) := by
  cases r <;> cases b <;> cases key <;> decide

def atPort (p : Port) (x : Pt) : Pt :=
  (east (poleAt p)).ray x.1 + (poleAt p).ray x.2 + p.base

theorem at_zero (p : Port) (k : ℤ) : atPort p (0,k) = p.point k := by
  rw [pole_eq]
  simp only [atPort]
  cases east (poleAt p) <;> simp [Pole.ray]

theorem step_at (p : Port) {a b : Pt} (e : step a b) : step (atPort p a) (atPort p b) := by
  cases w : poleAt p <;>
    simp [atPort,w,east,Pole.ray,step,abs_eq_max_neg] at * <;> omega

end VertexDecision.Universal.Wire
