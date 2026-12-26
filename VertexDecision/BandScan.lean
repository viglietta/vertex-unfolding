import VertexDecision.PinScan
import VertexDecision.UniformSpace

namespace VertexDecision.Scan
open Flare Cap Cap.Pins Tilt

variable {U K R : Type}

def sides [Fintype R] [DecidableEq R] [DecidableEq U] (own : R → U) (C : R → P2)
    (i : R) := (Finset.univ.filter fun j => own j = own i ∧ j ≠ i).image C

abbrev Signs := Finset (P2 × Finset P2)

def signed [Fintype R] [DecidableEq R] [DecidableEq U] (own : R → U) (C : R → P2)
    (sig : Signs) (B : ℚ) (i : R) : ℚ :=
  let r := (Finset.univ.filter fun j => (C i).1 < (C j).1).card
  let q := B+4+4*r
  if (C i,sides own C i) ∈ sig then q else -q

def bands [DecidableEq U] (root : U) (parent : U → U) (turn : U → ℚ) (L : ℚ) :
    ℕ → U → P2
  | 0,_ => (0,1)
  | k+1,x =>
    if x = root then (0,1)
    else
      let b := bands root parent turn L k (parent x)
      (b.1+b.2*turn x,b.2/L)

variable [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U]

def normals (own : R → U) (C : R → P2) (sig : Signs) (B : ℚ)
    (root : U) (parent : U → U) (port : U → R) (x : U) :=
  let d := bands root parent (signed own C sig B ∘ port) (B+5+4*Fintype.card R)
    (Fintype.card U) x
  (d.1,d.2-1)

variable {A : Pins U K R}

omit [Fintype R] [DecidableEq R] in
theorem bands_eq (P : A.Ancestry) (k : R → ℚ) {L : ℚ} (h : 0 < L) (n : ℕ)
    (x : U) (b : P.level x < n) :
    bands P.root P.prev (k ∘ P.port) L n x =
      ((P.frame L h k x).mid,(P.frame L h k x).radius) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [bands]
    by_cases e : x = P.root
    · rw [if_pos e,Ancestry.frame,dite_eq_left e]
      rfl
    · have a : P.Child (P.prev x) x := ⟨e,rfl⟩
      have := P.earlier a
      rw [if_neg e,ih _ (by omega),P.refine_frame L h k a]
      rfl

omit [Fintype R] [DecidableEq R] [DecidableEq U] in
theorem level_small (P : A.Ancestry) (x : U) : P.level x < Fintype.card U := by
  classical
  rw [Ancestry.level,← Finset.card_univ]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset ..,fun a => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (a (Finset.mem_univ x))).2

end VertexDecision.Scan
