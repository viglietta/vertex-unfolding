import Bridge.NCLWord
import Complexity.ChainThreeSAT

namespace Bridge.PortWrite
open Complexity SingleCut SingleCut.Marked

abbrev n (F : SAT.CNF) := (SAT.encode F).length + 1

def start (F : SAT.CNF) (i : Nat) : Bool :=
  decide ([ThreeSAT.pos i] ∈ F)

def Good (F : SAT.CNF) : Prop :=
  SAT.IsThreeCNF F ∧ ∀ c ∈ F, c ≠ []

theorem below (F : SAT.CNF) {c : SAT.Clause} (hc : c ∈ F) :
    ThreeSAT.ClauseBelow (n F) c := by
  have h := ChainThreeSAT.decoded_below_length (SAT.decode_encode F) c hc
  exact fun l hl => Nat.lt_succ_of_lt (h l hl)

def port (F : SAT.CNF) (l : SAT.Literal) : Lit (Fin (n F)) :=
  (⟨l.var % n F, Nat.mod_lt _ (Nat.zero_lt_succ _)⟩, l.positive)

def node (F : SAT.CNF) : SAT.Clause → Node (Fin (n F))
  | [] => .orNode (0,true) (0,true) (0,true)
  | [a] => .orNode (port F a) (port F a) (port F a)
  | [a,b] => .orNode (port F a) (port F b) (port F b)
  | a::b::c::_ => .orNode (port F a) (port F b) (port F c)

def nodes (F : SAT.CNF) : List (Node (Fin (n F))) := F.map (node F)

theorem cases_width (c : SAT.Clause) (h : c.length ≤ 3) (ne : c ≠ []) :
    (∃ a, c = [a]) ∨ (∃ a b, c = [a,b]) ∨ (∃ a b d, c = [a,b,d]) := by
  match c with
  | [] => exact (ne rfl).elim
  | [a] => exact .inl ⟨a,rfl⟩
  | [a,b] => exact .inr (.inl ⟨a,b,rfl⟩)
  | [a,b,d] => exact .inr (.inr ⟨a,b,d,rfl⟩)
  | _::_::_::_::_ => simp at h

theorem atom (F : SAT.CNF) (x : Fin (n F) → Bool) (y : SAT.Assignment)
    (agree : ∀ i : Fin (n F), x i = y i.val)
    (l : SAT.Literal) (hl : l.var < n F) :
    x (port F l).1 = (port F l).2 ↔ SAT.evalLiteral y l = true := by
  rw [agree]
  simp only [port,Nat.mod_eq_of_lt hl]
  cases q : l.positive <;> simp [SAT.evalLiteral,q]

theorem flow (F : SAT.CNF) (x : Fin (n F) → Bool) (a b c : SAT.Literal) :
    2 ≤ inflow x (.orNode (port F a) (port F b) (port F c)) ↔
    x (port F a).1 = (port F a).2 ∨ x (port F b).1 = (port F b).2 ∨
    x (port F c).1 = (port F c).2 := by
  simp only [inflow,incoming]
  split <;> split <;> split <;> simp_all

theorem one (F : SAT.CNF) (h : Good F) (x : Fin (n F) → Bool)
    (y : SAT.Assignment) (agree : ∀ i : Fin (n F), x i = y i.val)
    (c : SAT.Clause) (hc : c ∈ F) :
    2 ≤ inflow x (node F c) ↔ SAT.evalClause y c = true := by
  have each := fun l hl => atom F x y agree l (below F hc l hl)
  rcases cases_width c (h.1 c hc) (h.2 c hc) with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨a,b,d,rfl⟩
  · simp [node,flow,SAT.evalClause,each a (by simp)]
  · simp [node,flow,SAT.evalClause,each a (by simp),each b (by simp)]
  · simp [node,flow,SAT.evalClause,each a (by simp),each b (by simp),each d (by simp)]

theorem valid_iff (F : SAT.CNF) (h : Good F) (x : Fin (n F) → Bool)
    (y : SAT.Assignment) (agree : ∀ i : Fin (n F), x i = y i.val) :
    valid (nodes F) x ↔ SAT.evalCNF y F = true := by
  simp only [valid,nodes,List.forall_mem_map,SAT.evalCNF,List.all_eq_true]
  exact forall_congr' fun c => forall_congr' fun hc => one F h x y agree c hc

def input (F : SAT.CNF) (h : Good F) (ok : SAT.evalCNF (start F) F = true) :
    Instance (n F) where
  nodes := nodes F
  start := fun i => start F i.val
  marked := ⟨0,Nat.zero_lt_succ _⟩
  legal := (valid_iff F h _ (start F) (fun _ => rfl)).mpr ok

end Bridge.PortWrite
