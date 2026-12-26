module

public import ConvexUnfolding.Formula.CountingBijection

/-!
# Parsimonious positive balanced weights for short clauses

Copyright (c) 2026 Robert D. Barish. Apache-2.0.

The old balancing expression was correct for clauses of exactly three
literals. The actual new compiler permits short clauses, so this module uses
the corrected expression `3 * target - rawWeights.sum`. Its positivity,
exclusion, exact balance, size contract, and solution bijection are proved.
-/

@[expose] public section

namespace ConvexUnfolding.CountingSource

open Complexity.SAT ConvexUnfolding.Radix ConvexUnfolding.SATEncoding
  ConvexUnfolding.SATWeights ConvexUnfolding.FiniteSum

def correctedBalancer (variables : List Nat) (f : CNF) : Nat :=
  3*target variables f-(rawWeights variables f).sum

def correctedWeights (variables : List Nat) (f : CNF) : List Nat :=
  rawWeights variables f ++ [correctedBalancer variables f]

theorem clauseDigits_all_short (f : CNF) :
    clauseDigits (fun _ => true) (fun _ => true) f
      (List.replicate f.length (true,true))=f.map (fun c => c.length+3) := by
  induction f with
  | nil => rfl
  | cons c f ih =>
      simp [List.replicate_succ,clauseDigits,countSelected_all,ih,Nat.add_assoc]

theorem raw_sum_short (variables : List Nat) (hnd : variables.Nodup) (f : CNF)
    (hc : Covers variables f) :
    (rawWeights variables f).sum=
      2*variableBlock variables f+value 8 (f.map (fun c => c.length+3)) := by
  rw [raw_sum_eq_all,selectedWeight_eq_value _ _ hnd hc (by simp)]
  have hv : variableDigits (fun _ => true) (fun _ => true) variables=
      List.replicate variables.length 2 := by simp [variableDigits,List.map_const']
  rw [selectedDigits,clauseDigits_all_short,hv,value_append]
  rw [value_replicate variables.length 2]
  simp [variableBlock,Nat.mul_left_comm,Nat.add_comm]

theorem clause_total_le_six (f : CNF) (hf : IsThreeCNF f) :
    value 8 (f.map (fun c => c.length+3))≤6*clauseUnit f := by
  induction f with
  | nil => simp [value,clauseUnit]
  | cons c f ih =>
      have hc : c.length≤3 := hf c (by simp)
      have ht : IsThreeCNF f := by intro d hd; exact hf d (by simp [hd])
      have hb := ih ht
      simp only [List.map_cons,value,clauseUnit,List.length_cons,List.replicate_succ] at *
      omega

theorem raw_sum_le_short (variables : List Nat) (hnd : variables.Nodup) (f : CNF)
    (hf : IsThreeCNF f) (hc : Covers variables f) :
    (rawWeights variables f).sum≤2*variableBlock variables f+6*clauseUnit f := by
  rw [raw_sum_short variables hnd f hc]
  have h := clause_total_le_six f hf
  omega

theorem correctedBalancer_gt (variables : List Nat) (hnd : variables.Nodup)
    (f : CNF) (hf : IsThreeCNF f) (hc : Covers variables f) (hne : f≠[]) :
    target variables f<correctedBalancer variables f := by
  have hs := raw_sum_le_short variables hnd f hf hc
  have hp := clauseUnit_pos hne
  have ht := target_eq variables f
  unfold correctedBalancer
  omega

theorem correctedWeights_total (variables : List Nat) (hnd : variables.Nodup)
    (f : CNF) (hf : IsThreeCNF f) (hc : Covers variables f) :
    (correctedWeights variables f).sum=3*target variables f := by
  have hs := raw_sum_le_short variables hnd f hf hc
  have ht := target_eq variables f
  simp only [correctedWeights,List.sum_append,List.sum_cons,List.sum_nil,
    Nat.add_zero,correctedBalancer]
  omega

theorem correctedWeights_length (variables : List Nat) (f : CNF) :
    (correctedWeights variables f).length=2*(variables.length+f.length)+1 := by
  simp [correctedWeights,rawWeights,pairWeights_length,rawRows,truthRows,slackRows_length]

theorem correctedWeights_contract (variables : List Nat) (hnd : variables.Nodup)
    (f : CNF) (hf : IsThreeCNF f) (hc : Covers variables f) (hne : f≠[]) :
    3≤(correctedWeights variables f).length ∧
    (∀w∈correctedWeights variables f, 0<w) ∧
    (correctedWeights variables f).sum=3*target variables f ∧
    0<target variables f ∧ target variables f<4^(correctedWeights variables f).length := by
  have hg := correctedBalancer_gt variables hnd f hf hc hne
  have hp := clauseUnit_pos hne
  refine ⟨?_,?_,correctedWeights_total variables hnd f hf hc,?_,?_⟩
  · rw [correctedWeights_length]
    cases f with
    | nil => contradiction
    | cons c f => simp; omega
  · intro w hw
    rcases List.mem_append.mp hw with hraw | hbal
    · exact rawWeights_positive variables f w hraw
    · have he : w=correctedBalancer variables f := by simpa using hbal
      rw [he]
      omega
  · rw [target_eq]
    omega
  · rw [correctedWeights_length]
    exact Nat.lt_trans (target_lt_eight variables f) (eight_pow_lt_four _)

theorem large_solution_is_append_false (weights : List Nat) (T extra : Nat)
    (he : T<extra) (b : IndexedSubsetSolution (weights++[extra]) T) :
    ∃a : IndexedSubsetSolution weights T, b.val=a.val++[false] := by
  have hl : b.val.length=weights.length+1 := by simpa using b.property.1
  obtain ⟨bs,rest,hb,hr,hsplit⟩ := list_split hl
  cases rest with
  | nil => simp at hr
  | cons flag tail =>
      have ht : tail=[] := List.eq_nil_of_length_eq_zero (by simpa using hr)
      subst tail
      have hsum := b.property.2
      rw [hsplit,choose_append hb] at hsum
      cases flag with
      | false => exact ⟨⟨bs,hb,by simpa [choose] using hsum⟩,hsplit⟩
      | true => simp [choose] at hsum; omega

/-- An excluded balancing entry has exactly one extension, not merely an
existential preservation of the decision problem. -/
theorem append_large_bijection (weights : List Nat) (T extra : Nat) (he : T<extra) :
    Nonempty (SolutionBijection (IndexedSubsetSolution weights T)
      (IndexedSubsetSolution (weights++[extra]) T)) := by
  classical
  let forward : IndexedSubsetSolution weights T → IndexedSubsetSolution (weights++[extra]) T :=
    fun a => ⟨a.val++[false],by simp [a.property.1],
      by simp [choose_append a.property.1,choose,a.property.2]⟩
  let backward : IndexedSubsetSolution (weights++[extra]) T → IndexedSubsetSolution weights T :=
    fun b => Classical.choose (large_solution_is_append_false weights T extra he b)
  have hb : ∀b, b.val=(backward b).val++[false] :=
    fun b => Classical.choose_spec (large_solution_is_append_false weights T extra he b)
  refine ⟨⟨forward,backward,?_,?_⟩⟩
  · intro a
    apply Subtype.ext
    have h := hb (forward a)
    exact (List.append_cancel_right h).symm
  · intro b
    apply Subtype.ext
    exact (hb b).symm

def SolutionBijection.comp {α β γ : Type} (ab : SolutionBijection α β)
    (bc : SolutionBijection β γ) : SolutionBijection α γ where
  forward := fun a => bc.forward (ab.forward a)
  backward := fun c => ab.backward (bc.backward c)
  backward_forward := by intro a; rw [bc.backward_forward,ab.backward_forward]
  forward_backward := by intro c; rw [ab.forward_backward,bc.forward_backward]

/-- Actual finite solution sets are in bijection for the positive balanced
scalar instance, for any declared variable range covering a nonempty 3-CNF. -/
theorem finite_sat_balanced_bijection (n : Nat) (f : CNF) (hf : IsThreeCNF f)
    (hc : Covers (List.range n) f) (hne : f≠[]) :
    Nonempty (SolutionBijection (FiniteSatSolution n f)
      (IndexedSubsetSolution (correctedWeights (List.range n) f) (target (List.range n) f))) := by
  obtain ⟨ab⟩ := finite_sat_raw_bijection n f hf hc
  obtain ⟨bc⟩ := append_large_bijection (rawWeights (List.range n) f)
    (target (List.range n) f) (correctedBalancer (List.range n) f)
    (correctedBalancer_gt (List.range n) List.nodup_range f hf hc hne)
  exact ⟨ab.comp bc⟩

end ConvexUnfolding.CountingSource
