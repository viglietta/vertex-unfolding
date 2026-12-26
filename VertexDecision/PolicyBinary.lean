import VertexDecision.PolicyUpper
import VertexDecision.HingeBinary

namespace VertexDecision.PolicyPrint
open Flare Variants ETR

def axes (n m : ℕ) := n*n + (n*m+n*(n*m))
def reserve (n m : ℕ) := labels n m + (n + (n*n+axes n m*3))
def slots (n m : ℕ) := reserve n m + (n*m+n)

theorem slot_count (n m : ℕ) :
    slots n m = 6*n*m + 3*n + 7*n^2 + 3*n^2*m := by
  unfold slots reserve labels axes
  ring

def indexAxes (n m : ℕ) : ContactOptions.Printer.Slot (Fin n) (Fin m) ≃ Fin (axes n m) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv

def indexBase (n m : ℕ) :
    ContactOptions.Printer.Vars (Fin n) (Fin m) ≃ Fin (reserve n m) :=
  (Equiv.sumCongr (VertexDecision.number n m)
    ((Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sumCongr finProdFinEquiv
        ((Equiv.prodCongr (indexAxes n m) (Equiv.refl _)).trans finProdFinEquiv)).trans
          finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

def index (n m : ℕ) : Vars (Fin n) (Fin m) ≃ Fin (slots n m) :=
  (Equiv.sumCongr (indexBase n m)
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

variable {n m l : ℕ}

def width (n l : ℕ) := 2 * max n.log2 l + 6

theorem term_length {x : Term (Fin n)} (h : x.bounded l) :
    (Binary.term x).length ≤ width n l * x.size := by
  induction x with
  | var i =>
    have le : i.val.log2 ≤ n.log2 := by
      by_cases e : i.val = 0
      · simp [e]
      exact Nat.le_of_lt_succ ((Nat.log2_lt e).mpr (i.isLt.trans Nat.lt_log2_self))
    simp only [Binary.term,List.length_cons,Binary.number_length,Term.size,mul_one,width]
    omega
  | int z =>
    have a := digits_lt (z:=z) (l:=l) h
    simp only [Binary.term,List.length_cons,Binary.integer_length,Term.size,mul_one,width]
    omega
  | add x y a b | sub x y a b | mul x y a b =>
    have i := a h.1
    have j := b h.2
    have w : 3 ≤ width n l := by unfold width; omega
    simp only [Binary.term,List.length_cons,List.length_append,Term.size,mul_add,mul_one]
    omega

theorem body_length {x : Formula (Fin n)} (h : x.quadratic l) :
    (Binary.body x).length ≤ width n l * x.size := by
  have w : 3 ≤ width n l := by unfold width; omega
  induction x with
  | const b => simpa [Binary.body,Formula.size] using w
  | eq x y | le x y | lt x y =>
    have a := term_length (x:=x) (l:=l) h.2.2.1
    have b := term_length (x:=y) (l:=l) h.2.2.2
    simp only [Binary.body,List.length_cons,List.length_append,Formula.size,mul_add,mul_one]
    omega
  | and x y a b | or x y a b =>
    have i := a h.1
    have j := b h.2
    simp only [Binary.body,List.length_cons,List.length_append,Formula.size,mul_add,mul_one]
    omega

def numbered (x : Clause (Fin n) (Fin m)) := x.rename (index n m)
def encode (x : Clause (Fin n) (Fin m)) : Binary.Word := Binary.sentence (numbered x)

theorem decode_encode (x : Clause (Fin n) (Fin m)) :
    Binary.parse (encode x) = ⟨slots n m,numbered x⟩ :=
  Binary.input_ok ⟨_,numbered x⟩

theorem encode_sat (x : Clause (Fin n) (Fin m)) :
    Binary.sat (encode x) ↔ ∃ w, x.eval w :=
  (Binary.sentence_sat (numbered x)).trans (x.rename_iff (index n m))

theorem encode_length {x : Clause (Fin n) (Fin m)} (h : x.quadratic l) :
    (encode x).length ≤ slots n m + 1 + width (slots n m) l * x.size := by
  obtain ⟨sz,q⟩ := x.preserve (index n m) l
  rw [encode,Binary.sentence,List.length_append,Binary.unary,List.length_append,
    List.length_replicate,List.length_singleton]
  exact Nat.add_le_add le_rfl ((body_length (q.mpr h)).trans_eq
    (congrArg (width (slots n m) l * ·) sz))

def print (a : Indexed n m) (d : Frame (Fin n) (Fin m)) (p : Policy) : Binary.Word :=
  encode (build (List.finRange n) a.row d a.coord a.root p)

theorem binary_upper (a : Indexed n m) (d : Frame (Fin n) (Fin m)) (p : Policy)
    {k b : ℕ} (degree : ∀ v, (star (List.finRange n) a.row v).length ≤ k)
    (arity : ∀ i, (a.row i).length ≤ b) (bound : CoordBound a.coord l)
    {face : Fin n → V3 → Prop} {adj : Fin m → Fin m → Prop}
    (P : PolyhedralSphere face (spatial ∘ a.coord) (uses a.row) adj) :
    (print a d p).length ≤ slots n m + 1 + width (slots n m) (2*l+4) *
      cost p n (corners (List.finRange n) a.row) b k ∧
    (Binary.sat (print a d p) ↔ Unfolds p d (spatial ∘ a.coord) (uses a.row)) := by
  obtain ⟨s,q,r⟩ := upper (List.finRange n) a.row d degree a.coord a.root p arity bound
    (by simp) P
  rw [List.length_finRange] at s
  exact ⟨(encode_length q).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ s) _),
    (encode_sat _).trans r⟩

end VertexDecision.PolicyPrint
