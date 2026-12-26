import Bridge.NCLGraph
import Bridge.GateInitTools

namespace Bridge.Emit
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps SectionE.RegisteredWordViews SectionF.RegisteredIteration

variable {n : Nat}

def ones (k : Nat) : Word := List.replicate k true

@[simp] theorem ones_length (k : Nat) : (ones k).length = k := List.length_replicate

theorem head_poly {f : Word → Word} (hf : PolyTime f) :
    PolyTime (fun z => [(f z).headD false]) :=
  polyTime_congr (fun _ => headWord_spec _) (polyTime_comp (g:=headWord) headWord_polyTime hf)

theorem tail_poly {f : Word → Word} (hf : PolyTime f) :
    PolyTime (fun z => (f z).tail) := polyTime_comp (g:=tailWord) tailWord_polyTime hf

def peel (w : Word) : Word := if w.headD false then w.tail else w

theorem peel_poly : PolyTime peel := cond_poly polyTime_id (tail_poly polyTime_id) polyTime_id

theorem peel_bound (w : Word) : (peel w).length ≤ w.length := by
  unfold peel
  split <;> simp

def strip (w : Word) : Word := iter peel w.length w

theorem strip_poly : PolyTime strip :=
  iterateWith_polyTime _ _ _ (iterateWord_polyTime_of_nonexpanding _ peel_poly peel_bound)
    polyTime_id polyTime_id

theorem strip_unary (i : Nat) (w : Word) : strip (NCLWord.unary i ++ w) = false :: w := by
  induction i with
  | zero =>
    suffices ∀ k, iter peel k (false :: w) = false :: w from this _
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  | succ i ih =>
    rw [show NCLWord.unary (i+1) = true :: NCLWord.unary i by
      simp [NCLWord.unary,List.replicate_succ]]
    exact ih

def amount (w : Word) : Word := ones (w.drop (strip w).length).length
def after (w : Word) : Word := (strip w).tail

theorem amount_poly : PolyTime amount := repeat_poly true (drop_poly polyTime_id strip_poly)
theorem after_poly : PolyTime after := tail_poly strip_poly

@[simp] theorem amount_unary (i : Nat) (w : Word) : amount (NCLWord.unary i ++ w) = ones i := by
  rw [amount,strip_unary]
  simp [NCLWord.unary]

@[simp] theorem after_unary (i : Nat) (w : Word) : after (NCLWord.unary i ++ w) = w := by
  rw [after,strip_unary]
  rfl

theorem after_bound (w : Word) : (after w).length ≤ w.length := by
  suffices ∀ k, (iter peel k w).length ≤ w.length by
    simp only [after,strip,List.length_tail]
    exact Nat.le_trans (Nat.sub_le _ _) (this _)
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [iter_succ_outer]; exact Nat.le_trans (peel_bound _) ih

def skipLit (w : Word) := after w.tail
def skipNode (w : Word) := skipLit (skipLit (skipLit w.tail))

theorem skipLit_poly : PolyTime skipLit := after_poly.comp (tail_poly polyTime_id)
theorem skipNode_poly : PolyTime skipNode :=
  skipLit_poly.comp (skipLit_poly.comp (skipLit_poly.comp (tail_poly polyTime_id)))

theorem skipNode_bound (w : Word) : (skipNode w).length ≤ w.length := by
  have h (v : Word) : (skipLit v).length ≤ v.length :=
    Nat.le_trans (after_bound _) (by simp)
  exact Nat.le_trans (h _) (Nat.le_trans (h _) (Nat.le_trans (h _) (by simp)))

@[simp] theorem skipLit_spec (l : Lit (Fin n)) (w : Word) :
    skipLit (NCLWord.literal l ++ w) = w := by
  simp [skipLit,NCLWord.literal]

@[simp] theorem skipNode_spec (v : Node (Fin n)) (w : Word) :
    skipNode (NCLWord.node v ++ w) = w := by
  cases v <;> simp [skipNode,NCLWord.node,List.append_assoc]

def marked (w : Word) := amount (secondWord w)
def count (w : Word) := amount (after (secondWord w))
def body (w : Word) := after (after (secondWord w))

theorem marked_poly : PolyTime marked := amount_poly.comp secondWord_polyTime
theorem count_poly : PolyTime count := amount_poly.comp (after_poly.comp secondWord_polyTime)
theorem body_poly : PolyTime body := after_poly.comp (after_poly.comp secondWord_polyTime)

variable (I : Instance n)

@[simp] theorem first_spec : firstWord (NCLWord.encode I) = List.ofFn I.start := by
  rw [NCLWord.encode,firstWord_pair]

@[simp] theorem marked_spec : marked (NCLWord.encode I) = ones I.marked.val := by
  simp [marked,NCLWord.encode]

@[simp] theorem count_spec : count (NCLWord.encode I) = ones I.nodes.length := by
  simp [count,NCLWord.encode]

@[simp] theorem body_spec : body (NCLWord.encode I) = I.nodes.flatMap NCLWord.node := by
  simp [body,NCLWord.encode]

end Bridge.Emit
