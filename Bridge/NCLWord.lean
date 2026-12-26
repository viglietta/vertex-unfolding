import SingleCut.Main
import Complexity.StackPair

namespace Bridge.NCLWord

open Complexity Complexity.StackPair SingleCut SingleCut.Marked

abbrev Input := Σ n, Instance n

variable {n : Nat}

def unary (k : Nat) : Word := List.replicate k true ++ [false]

def readNat : Word → Option (Nat × Word)
  | [] => none
  | false :: w => some (0,w)
  | true :: w => do
    let (k,rest) ← readNat w
    return (k+1,rest)

@[simp] theorem unary_roundtrip (k : Nat) (tail : Word) :
    readNat (unary k ++ tail) = some (k,tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) = true :: unary k by simp [unary, List.replicate_succ]]
    simp [readNat, ih]

def readIndex (n : Nat) (w : Word) : Option (Fin n × Word) := do
  let (i,rest) ← readNat w
  if h : i < n then some (⟨i,h⟩,rest) else none

@[simp] theorem index_roundtrip (i : Fin n) (tail : Word) :
    readIndex n (unary i.val ++ tail) = some (i,tail) := by
  simp [readIndex,i.isLt]

def literal (l : Lit (Fin n)) : Word := l.2 :: unary l.1.val

def readLit (n : Nat) : Word → Option (Lit (Fin n) × Word)
  | [] => none
  | b :: w => do
    let (i,rest) ← readIndex n w
    return ((i,b),rest)

@[simp] theorem literal_roundtrip (l : Lit (Fin n)) (tail : Word) :
    readLit n (literal l ++ tail) = some (l,tail) := by
  simp [literal,readLit]

def node : Node (Fin n) → Word
  | .orNode a b c => false :: (literal a ++ literal b ++ literal c)
  | .andNode a b c => true :: (literal a ++ literal b ++ literal c)

def readNode (n : Nat) : Word → Option (Node (Fin n) × Word)
  | [] => none
  | tag :: w => do
    let (a,u) ← readLit n w
    let (b,v) ← readLit n u
    let (c,rest) ← readLit n v
    return ((if tag then .andNode a b c else .orNode a b c),rest)

@[simp] theorem node_roundtrip (v : Node (Fin n)) (tail : Word) :
    readNode n (node v ++ tail) = some (v,tail) := by
  cases v <;> simp [node,readNode,List.append_assoc]

def readNodes (n : Nat) : Nat → Word → Option (List (Node (Fin n)) × Word)
  | 0, w => some ([],w)
  | k+1, w => do
    let (v,u) ← readNode n w
    let (vs,rest) ← readNodes n k u
    return (v::vs,rest)

@[simp] theorem nodes_roundtrip (vs : List (Node (Fin n))) :
    readNodes n vs.length (vs.flatMap node) = some (vs,[]) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [readNodes, ih]

def legalCheck (nodes : List (Node (Fin n))) (x : Fin n → Bool) : Bool :=
  nodes.all fun v => decide (2 ≤ inflow x v)

@[simp] theorem legalCheck_iff (nodes : List (Node (Fin n))) (x : Fin n → Bool) :
    legalCheck nodes x = true ↔ valid nodes x := by
  simp [legalCheck, List.all_eq_true, valid]

def encode (I : Instance n) : Word :=
  pairWords (List.ofFn I.start)
    (unary I.marked.val ++ (unary I.nodes.length ++ I.nodes.flatMap node))

def accept (n : Nat) (x : Fin n → Bool) (e : Fin n) (nodes : List (Node (Fin n))) :
    Option Input :=
  if h : legalCheck nodes x = true then
    some ⟨n, nodes, x, e, (legalCheck_iff nodes x).mp h⟩
  else none

def candidateBody (n : Nat) (bits w : Word) : Option Input := do
  let (e,u) ← readIndex n w
  let (k,v) ← readNat u
  let (nodes,tail) ← readNodes n k v
  if tail.isEmpty then accept n (fun i => bits.getD i.val false) e nodes else none

def candidate (w : Word) : Option Input := do
  let (bits,body) ← decodePair w
  candidateBody bits.length bits body

theorem candidate_encode (I : Instance n) : candidate (encode I) = some ⟨n,I⟩ := by
  have bits : (fun i : Fin n => (List.ofFn I.start).getD i.val false) = I.start := by
    funext i
    simp [List.getD_eq_getElem?_getD]
  have h := (legalCheck_iff I.nodes I.start).mpr I.legal
  simp [candidate,encode]
  simp only [candidateBody, index_roundtrip, bits]
  simp [accept,h]

def parse (w : Word) : Option Input := do
  let i ← candidate w
  if encode i.2 = w then some i else none

@[simp] theorem parse_encode (I : Instance n) : parse (encode I) = some ⟨n,I⟩ := by
  simp [parse,candidate_encode]

theorem parse_iff (w : Word) (i : Input) : parse w = some i ↔ w = encode i.2 := by
  constructor
  · intro h
    cases hc : candidate w with
    | none => simp [parse,hc] at h
    | some j =>
      by_cases ok : encode j.2 = w
      · have eq : j = i := by simpa [parse,hc,ok] using h
        subst j
        exact ok.symm
      · simp [parse,hc,ok] at h
  · rintro rfl
    exact parse_encode i.2

def locked : Instance 1 where
  nodes := [.orNode (0,false) (0,false) (0,false)]
  start := fun _ => false
  marked := 0
  legal := by simp [valid,inflow,incoming]

theorem nonreversing : ¬ locked.canReverse := by
  rintro ⟨y,path,changed⟩
  have final : valid locked.nodes y := by
    have keep {x z : Fin 1 → Bool} (p : Reach (Flip (valid locked.nodes)) x z)
        (hx : valid locked.nodes x) : valid locked.nodes z := by
      induction p with
      | refl => exact hx
      | step e _ ih => exact ih e.2.1
    exact keep path locked.legal
  cases hy : y 0 <;> simp [locked,valid,inflow,incoming,hy] at final changed

def decode (w : Word) : Input := (parse w).getD ⟨1,locked⟩

@[simp] theorem decode_encode (I : Instance n) : decode (encode I) = ⟨n,I⟩ := by
  simp [decode]

def language : Language := fun w => (decode w).2.canReverse

theorem malformed {w : Word} (bad : parse w = none) : ¬ language w := by
  have eq : decode w = ⟨1,locked⟩ := by simp [decode,bad]
  rw [language,eq]
  exact nonreversing

@[simp] theorem language_encode (I : Instance n) : language (encode I) ↔ I.canReverse := by
  rw [language,decode_encode]

theorem exact (w : Word) :
    language w ↔ ∃ n, ∃ I : Instance n, w = encode I ∧ I.canReverse := by
  constructor
  · intro h
    cases p : parse w with
    | none => exact (malformed p h).elim
    | some i =>
      have eq := (parse_iff w i).mp p
      exact ⟨_, i.2, eq, (language_encode i.2).mp (eq ▸ h)⟩
  · rintro ⟨n,I,rfl,h⟩
    exact (language_encode I).mpr h

theorem injective {i j : Input} (h : encode i.2 = encode j.2) : i = j := by
  have eq := congrArg decode h
  simpa only [decode_encode] using eq

private theorem node_size (v : Node (Fin n)) : (node v).length ≤ 3*n+4 := by
  cases v with
  | orNode a b c | andNode a b c =>
    simp [node,literal,unary]
    omega

private theorem nodes_size (vs : List (Node (Fin n))) :
    (vs.flatMap node).length ≤ (3*n+4)*vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := node_size v
    omega

theorem lengths (I : Instance n) :
    n ≤ (encode I).length ∧ I.nodes.length ≤ (encode I).length ∧
    (encode I).length ≤ 3*n + 2 + (3*n+5)*I.nodes.length := by
  have nodeBound := nodes_size I.nodes
  have edgeBound := I.marked.isLt
  have eq : (3*n+5)*I.nodes.length = (3*n+4)*I.nodes.length+I.nodes.length :=
    Nat.succ_mul (3*n+4) _
  simp only [encode, pairWords, unary, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, List.length_ofFn]
  omega

theorem decoded_size (w : Word) :
    (decode w).1 ≤ w.length+1 ∧ (decode w).2.nodes.length ≤ w.length+1 := by
  cases p : parse w with
  | none =>
    have eq : decode w = ⟨1,locked⟩ := by simp [decode,p]
    rw [eq]
    simp [locked]
  | some i =>
    have eq : decode w = i := by simp [decode,p]
    rw [eq,(parse_iff w i).mp p]
    exact ⟨Nat.le_succ_of_le (lengths i.2).1, Nat.le_succ_of_le (lengths i.2).2.1⟩

end Bridge.NCLWord
