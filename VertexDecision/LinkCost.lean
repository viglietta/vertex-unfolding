import VertexDecision.DecisionBoth

namespace VertexDecision.Rim.Search
open Cap.Pins
variable {X : Type} [DecidableEq X] (all : List X) (edge : X → X → Bool)
    (root : X) (k : ℕ)

def work : ℕ → ℕ
  | 0 => 1
  | i+1 => work i + 1 + all.length*(2+(visit all edge root i).length*(k+2))

def scan (m k : ℕ) := 1+m*(2+m*(k+2))

theorem work_le (cover : ∀ x, x ∈ all) (n : ℕ) :
    work all edge root k n ≤ 1+n*scan all.length k := by
  induction n with
  | zero => simp [work]
  | succ i ih =>
    rw [work,Nat.succ_mul,← Nat.add_assoc,scan,← Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add_right ih _) (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (bound cover _)) _))

def arcCost (s : ℕ) := 9 + 2*(s+1) + s*(2+s*(4+4*(s+1)))
def budget (s : ℕ) := 1+s*scan s (arcCost s)+s+1

theorem budget_growth {s : ℕ} (p : 1 ≤ s) : Growth s (budget s) (budget 1) 6 := by
  let c := Growth.constant s
  have z := Growth.linear s
  have v := z.add (c 1) p
  have m := (c 4).add ((c 4).mul v) p
  have k := ((c 9).add ((c 2).mul v) p).add (z.mul ((c 2).add (z.mul m) p)) p
  have w := (c 1).add (z.mul ((c 2).add (z.mul (k.add (c 2) p)) p)) p
  exact (((c 1).add (z.mul w) p).add z p).add (c 1) p

theorem test_cost {s : ℕ} (cover : ∀ x, x ∈ all) (len : all.length ≤ s) (p : 1 ≤ s) :
    work all edge root (arcCost s) all.length + (visit all edge root all.length).length + 1 ≤
      budget 1*s^6 := by
  apply le_trans _ (budget_growth p)
  have a := work_le all edge root (arcCost s) cover all.length
  have b : (visit all edge root all.length).length ≤ s := (bound cover _).trans len
  refine Nat.add_le_add_right (Nat.add_le_add (a.trans ?_) b) _
  unfold scan
  gcongr

end VertexDecision.Rim.Search

namespace VertexDecision.ETR.Hinge
open Rim.Search

variable {F V : Type} (fs : List F) (vs : F → List V)

def entries := (fs.map fun f => (vs f).length * fs.length ^ 3).sum

theorem entries_le {s : ℕ} (rows : fs.length ≤ s) (arity : ∀ f, (vs f).length ≤ s) :
    entries fs vs ≤ s^5 := by
  have a := VertexDecision.Table.sumCost fs (fun f => (vs f).length * fs.length ^ 3)
    (s*s^3) (fun f _ => Nat.mul_le_mul (arity f) (Nat.pow_le_pow_left rows _))
  exact a.trans ((Nat.mul_le_mul_right _ rows).trans_eq (by ring))

theorem all_searches {s : ℕ} (rows : fs.length ≤ s) (arity : ∀ f, (vs f).length ≤ s) :
    entries fs vs * (Rim.Search.budget 1 * s^6) ≤ Rim.Search.budget 1*s^11 := by
  apply le_trans (Nat.mul_le_mul_right _ (entries_le fs vs rows arity))
  exact le_of_eq (by ring)

end VertexDecision.ETR.Hinge
