module

public import ConvexUnfolding.Nets.Guards.CnfGenPieces0
public import ConvexUnfolding.Nets.Guards.CnfGenPieces1
public import ConvexUnfolding.Nets.Guards.CnfGenPieces2
public import ConvexUnfolding.Nets.Guards.CnfGenPieces3
public import ConvexUnfolding.Nets.Guards.CnfGenPieces4
public import ConvexUnfolding.Nets.Guards.CnfGenPieces5
public import ConvexUnfolding.Nets.Guards.CnfGenPieces6

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Frozen CNF = generator output

Generated.
Proves `renamed_eq_gen : (List.range' 0 53094).map renClause = genAll`: the frozen CNF
(as the Lean data `guardCnf`), with variables renamed by the frozen table, is exactly the list
produced by the generator `genAll` of `ConvexUnfolding.Nets.Guards.GuardFormula`, clause by clause and literal by
literal. Assembled from the piece theorems; no new kernel evaluation except `zStart` values.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.Fib.Rup


theorem pieces_flatMap {α : Type} (g : Nat → α) (G : Nat → List α) (S : Nat → Nat) :
    ∀ (k z0 : Nat), (∀ i, i < k → S (z0 + i) ≤ S (z0 + i + 1) ∧
      (List.range' (S (z0 + i)) (S (z0 + i + 1) - S (z0 + i))).map g = G (z0 + i)) →
    S z0 ≤ S (z0 + k) ∧ (List.range' (S z0) (S (z0 + k) - S z0)).map g = (List.range' z0 k).flatMap G
  | 0, z0, _ => by simp
  | k+1, z0, h => by
    obtain ⟨hle, heq⟩ := h 0 (by omega)
    have ih := pieces_flatMap g G S k (z0 + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rw [show z0 + 1 + i = z0 + (i + 1) by omega]; exact this)
    obtain ⟨hle2, heq2⟩ := ih
    simp only [Nat.add_zero] at hle heq
    rw [show z0 + 1 + k = z0 + (k + 1) by omega] at hle2 heq2
    refine ⟨Nat.le_trans hle hle2, ?_⟩
    have hsplit : S (z0 + (k + 1)) - S z0 = (S (z0 + 1) - S z0) + (S (z0 + (k + 1)) - S (z0 + 1)) := by omega
    rw [hsplit, ← List.range'_append_1, List.map_append, heq,
      show S z0 + (S (z0 + 1) - S z0) = S (z0 + 1) by omega, heq2, List.range'_succ, List.flatMap_cons]

/-- Cumulative start of the clauses of helper `z` (`3 ≤ z ≤ 71`). -/
def zStart (z : Nat) : Nat := zStartData.getD (z - 3) 0

theorem struct_pieces : ∀ i, i < 68 → zStart (3 + i) ≤ zStart (3 + i + 1) ∧
    (List.range' (zStart (3 + i)) (zStart (3 + i + 1) - zStart (3 + i))).map renClause = genZ (3 + i) := by
  intro i hi
  match i, hi with
  | 0, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z3⟩
  | 1, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z4⟩
  | 2, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z5⟩
  | 3, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z6⟩
  | 4, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z7⟩
  | 5, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z8⟩
  | 6, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z9⟩
  | 7, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z10⟩
  | 8, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z11⟩
  | 9, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z12⟩
  | 10, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z13⟩
  | 11, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z14⟩
  | 12, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z15⟩
  | 13, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z16⟩
  | 14, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z17⟩
  | 15, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z18⟩
  | 16, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z19⟩
  | 17, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z20⟩
  | 18, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z21⟩
  | 19, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z22⟩
  | 20, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z23⟩
  | 21, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z24⟩
  | 22, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z25⟩
  | 23, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z26⟩
  | 24, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z27⟩
  | 25, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z28⟩
  | 26, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z29⟩
  | 27, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z30⟩
  | 28, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z31⟩
  | 29, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z32⟩
  | 30, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z33⟩
  | 31, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z34⟩
  | 32, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z35⟩
  | 33, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z36⟩
  | 34, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z37⟩
  | 35, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z38⟩
  | 36, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z39⟩
  | 37, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z40⟩
  | 38, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z41⟩
  | 39, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z42⟩
  | 40, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z43⟩
  | 41, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z44⟩
  | 42, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z45⟩
  | 43, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z46⟩
  | 44, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z47⟩
  | 45, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z48⟩
  | 46, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z49⟩
  | 47, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z50⟩
  | 48, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z51⟩
  | 49, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z52⟩
  | 50, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z53⟩
  | 51, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z54⟩
  | 52, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z55⟩
  | 53, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z56⟩
  | 54, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z57⟩
  | 55, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z58⟩
  | 56, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z59⟩
  | 57, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z60⟩
  | 58, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z61⟩
  | 59, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z62⟩
  | 60, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z63⟩
  | 61, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z64⟩
  | 62, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z65⟩
  | 63, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z66⟩
  | 64, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z67⟩
  | 65, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z68⟩
  | 66, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z69⟩
  | 67, _ => exact ⟨by decide, pieceOK_eq _ _ _ piece_z70⟩
  | i + 68, h => exact absurd h (by omega)

theorem range'_split (s m n t total : Nat) (h1 : s + m = t) (h2 : m + n = total) :
    List.range' s total = List.range' s m ++ List.range' t n := by
  subst h1; subst h2; exact List.range'_append_1.symm

theorem renamed_eq_gen : (List.range' 0 53094).map renClause = genAll := by
  have hs := (pieces_flatMap renClause genZ zStart 68 3 struct_pieces).2
  have h3 : zStart 3 = 0 := by decide
  have h71 : zStart (3 + 68) = 52272 := by decide
  rw [h3, h71, Nat.sub_zero] at hs
  rw [range'_split 0 52272 822 52272 53094 (by decide) (by decide),
    range'_split 52272 2 820 52274 822 (by decide) (by decide),
    range'_split 52274 813 7 53087 820 (by decide) (by decide),
    range'_split 52274 204 609 52478 813 (by decide) (by decide),
    range'_split 52478 204 405 52682 609 (by decide) (by decide),
    range'_split 52682 204 201 52886 405 (by decide) (by decide)]
  simp only [List.map_append]
  rw [hs, pieceOK_eq _ _ _ piece_tail, pieceOK_eq _ _ _ piece_edge0, pieceOK_eq _ _ _ piece_edge1,
    pieceOK_eq _ _ _ piece_edge2, pieceOK_eq _ _ _ piece_edge3, pieceOK_eq _ _ _ piece_hub]
  simp only [genAll, genStruct, genGeo, helpers, edgeTags, List.map_append, List.append_assoc]

end ConvexUnfolding.SectionI.H1Cert
