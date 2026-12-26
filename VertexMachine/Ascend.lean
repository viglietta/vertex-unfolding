import VertexMachine.Power
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Param
variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ} {p q : A → ℚ}
open Dyadic

open Scan
set_option linter.unusedSectionVars false
variable {V : A → Type} [∀ x, DecidableEq (V x)] {e : ∀ x, V x → Word}
   {r y : ∀ x, V x} {parent : ∀ x, V x → V x}

section
variable {D : Type} [DecidableEq D] (o : D) (f : D → D)
def ascend (v : D) : ℕ → D × List D
  | 0 => (v,[])
  | j+1 =>
    let z := ascend v j
    if z.1 = o then z else (f z.1,z.1::z.2)

theorem ascend_root (k : ℕ) : ascend o f o k = (o,[]) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ascend,ih]

theorem ascend_step (v : D) (a : v ≠ o) (k : ℕ) :
    ascend o f v (k+1) = ((ascend o f (f v) k).1,(ascend o f (f v) k).2 ++ [v]) := by
  induction k with
  | zero => simp [ascend,a]
  | succ k ih =>
    rw [ascend,ih,ascend]
    dsimp only
    split <;> rfl

def bandSum (turn : D → ℚ) (L : ℚ) (l : List D) :=
  ((∑ i : Fin l.length, turn (l.get i) / L^i.val),1/L^l.length)

theorem bandSum_extend (turn : D → ℚ) (L : ℚ) (l : List D) (v : D) :
    bandSum turn L (l ++ [v]) =
    ((bandSum turn L l).1 + (bandSum turn L l).2 * turn v, (bandSum turn L l).2/L) := by
  unfold bandSum
  dsimp only
  have h : (l ++ [v]).length = l.length + 1 := by simp
  rw [← Equiv.sum_comp (finCongr h.symm), Fin.sum_univ_castSucc]
  congr 1
  · apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      simp [List.get_eq_getElem,List.getElem_append_left]
    · simp [List.get_eq_getElem,List.getElem_append_right,div_eq_mul_inv]
      ring
  · rw [h,pow_succ,div_mul_eq_div_div]

theorem bands_formula (turn : D → ℚ) (L : ℚ) (k : ℕ) (v : D) :
    bands o f turn L k v = bandSum turn L (ascend o f v k).2 := by
  induction k generalizing v with
  | zero => simp [bands,bandSum,ascend]; exact (Finset.sum_of_isEmpty _).symm
  | succ k ih =>
    by_cases p : v = o
    · subst v
      rw [ascend_root,bands];simp [bandSum]
    rw [ascend_step o f v p, bands, ite_eq_right p,ih]
    exact (bandSum_extend _ _ _ _).symm
end

end Param
end
end VertexMachine
