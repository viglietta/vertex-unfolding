import VertexDecision.GateCode
import Mathlib.Data.Fintype.EquivFin

noncomputable section
namespace VertexDecision.Restrict
open VertexDecision.Array RealSystem

abbrev Var (V : Type) (m n : ℕ) :=
  Fin 5 ⊕ (V × Bool) ⊕ Fin (n+1) ⊕ (Fin n × Tick) ⊕ (Fin m × Aux)

variable {V W : Type} {m n : ℕ}

def fixed (i : Fin 5) : Var V m n := .inl i
def src (x : V) : Var V m n := .inr (.inl (x,false))
def alt (x : V) : Var V m n := .inr (.inl (x,true))
def clock (j : Fin (n+1)) : Var V m n := .inr (.inr (.inl j))
def tick (j : Fin n) (t : Tick) : Var V m n := .inr (.inr (.inr (.inl (j,t))))
def localVar (j : Fin m) (a : Aux) : Var V m n := .inr (.inr (.inr (.inr (j,a))))

def init : List (Equation (Var V m n)) :=
  [.one (fixed 0), .add (fixed 1) (fixed 1) (fixed 0),
   .add (fixed 0) (fixed 1) (fixed 2), .add (fixed 3) (fixed 3) (fixed 2),
   .add (fixed 0) (fixed 3) (fixed 4), .add (clock 0) (clock 0) (fixed 4)]

def start (j : Fin n) : List (Equation (Var V m n)) :=
  step (fixed 3) (fixed 2) (clock j.castSucc) (clock j.succ) (tick j)

def emit (G : List (Gate V)) (j : Fin G.length) : List (Equation (Var V G.length n)) :=
  encode (fixed 3) (fixed 2) (clock (Fin.last n)) src (localVar j) (G.get j)

def compileWith (vars : List V) (G : List (Gate V)) (n : ℕ) :
    List (Equation (Var V G.length n)) :=
  init ++ (vars.map fun x => .add (src x) (alt x) (fixed 2)) ++
    (List.finRange n).flatMap start ++ (List.finRange G.length).flatMap (emit G)

def enumeration (V : Type) [Fintype V] :=
  (List.finRange (Fintype.card V)).map (Fintype.equivFin V).symm

theorem enumerates [Fintype V] (x : V) : x ∈ enumeration V := by
  exact List.mem_map.mpr ⟨Fintype.equivFin V x,by simp,(Fintype.equivFin V).symm_apply_apply x⟩

def compile [Fintype V] (G : List (Gate V)) (n : ℕ) := compileWith (enumeration V) G n

private theorem runs_flat (X : W → ℝ) (f : Fin n → List (Equation W)) :
    Runs X ((List.finRange n).flatMap f) ↔ ∀ j, Runs X (f j) := by
  constructor
  · intro h j e he
    exact h _ (List.mem_flatMap.mpr ⟨j,by simp,he⟩)
  · intro h e he
    obtain ⟨j,_,k⟩ := List.mem_flatMap.mp he
    exact h _ e k

theorem runs_iff {G : List (Gate V)} {vars : List V} (complete : ∀ i, i ∈ vars)
    (X : Var V G.length n → ℝ) :
    Runs X (compileWith vars G n) ↔
      Runs X init ∧ (∀ x, X (src x)+X (alt x)=X (fixed 2)) ∧
      (∀ j, Runs X (start j)) ∧ ∀ j, Runs X (emit G j) := by
  have mirror : Runs X (vars.map fun x => .add (src x) (alt x) (fixed 2)) ↔
      ∀ x, X (src x)+X (alt x)=X (fixed 2) := by
    constructor
    · exact fun h x => h _ (List.mem_map.mpr ⟨x,complete x,rfl⟩)
    · intro h e he
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
      exact h x
  simp only [compileWith,append,runs_flat,mirror,and_assoc]

theorem clock_value {X : Var V m n → ℝ}
    (base : Runs X init) (advance : ∀ j, Runs X (start j)) :
    X (fixed 3) = 3/4 ∧ X (fixed 2) = 3/2 ∧
      ∀ j : Fin (n+1), X (clock j) = Center (rate j.val) := by
  simp only [init,cons,empty,and_true,Equation.holds] at base
  have hc : X (fixed 3) = 3/4 := by linarith
  have hk : X (fixed 2) = 3/2 := by linarith
  refine ⟨hc,hk,?_⟩
  intro j
  induction j using Fin.induction with
  | zero =>
    change X (clock 0) = Center (rate 0)
    rw [rate_zero,Center]
    linarith
  | succ j ih => exact step_sound hc hk ih (advance j)

theorem card (V : Type) [Fintype V] (m n : ℕ) :
    Fintype.card (Var V m n) = 6+2*Fintype.card V+14*n+59*m := by
  simp only [Var,Tick,Aux,PairAux,SqAux,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_option]
  ring

private theorem flat_length (f : V → List W) (xs : List V) (k : ℕ)
    (lim : ∀ x, (f x).length ≤ k) : (xs.flatMap f).length ≤ k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
    exact Nat.add_le_add ih (lim _)

theorem compileWith_length (vars : List V) (G : List (Gate V)) (n : ℕ) :
    (compileWith vars G n).length ≤ 6+vars.length+14*n+60*G.length := by
  simp only [compileWith,List.length_append,List.length_map]
  have base : (init (V := V) (m := G.length) (n := n)).length = 6 := rfl
  have a := flat_length (start (V := V) (m := G.length)) (List.finRange n) 14
    (by intro j; exact le_rfl)
  have b := flat_length (emit (n := n) G) (List.finRange G.length) 60
    (fun _ => encode_length _ _ _ _ _ _)
  rw [List.length_finRange] at a b
  omega

theorem compile_length [Fintype V] (G : List (Gate V)) (n : ℕ) :
    (compile G n).length ≤ 6+Fintype.card V+14*n+60*G.length := by
  simpa [compile,enumeration] using compileWith_length (enumeration V) G n

end VertexDecision.Restrict
