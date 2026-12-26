import VertexDecision.UniversalShearPin

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.Shear
open Cap Cap.Pins Tilt
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}
  {M C : ∀ i, R i → Tilt.P2}


theorem price (q : ℚ) : SmallRat (ratWord q).length (q:ℝ) := by
  have high (n : ℕ) (h : (natBits n).length ≤ (ratWord q).length) :
      n ≤ 2^(ratWord q).length := by
    have t := TargetRuntime.BinaryArithmetic.value_lt_pow_length (natBits n)
    rw [natBits_value] at t
    exact t.le.trans (Nat.pow_le_pow_right (by decide) h)
  refine ⟨q.num,q.den,by exact_mod_cast q.den_ne_zero,?_,?_,by simp [Rat.cast_def]⟩
  · rw [← Int.natCast_natAbs]
    exact_mod_cast high _ (by
      simp only [ratWord,SectionE.SignedRationalNormalization.encode,pairWords_length]
      omega)
  · rw [Int.abs_natCast]
    exact_mod_cast high _ (by
      simp only [ratWord,SectionE.SignedRationalNormalization.encode,pairWords_length]
      omega)

theorem pairPrice (p : P2) : SmallRat2 (xy p).length (real2 p) := by
  constructor
  · apply (price p.1).mono
    change _ ≤ (pairWords (ratWord p.1) (ratWord p.2)).length
    rw [pairWords_length]
    omega
  apply (price p.2).mono
  change _ ≤ (pairWords (ratWord p.1) (ratWord p.2)).length
  rw [pairWords_length]
  omega

theorem dominates {R : Type} {x : R} {l : List R} (m : x ∈ l) (f : R → Word) :
    (f x).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp m with rfl|z
    · exact Nat.le_add_right _ _
    exact (ih z).trans (Nat.le_add_left _ _)

omit [∀ i, DecidableEq (R i)] in
theorem priceT (flags : Print.All w e) (c : Maps w e (fun _ => xy) M) :
    ∃ n, Len w n ∧ ∀ i x, SmallRat2 (n i) (real2 (M i x)) := by
  obtain ⟨l,p,d⟩ := flags
  have g := Rows.transform p (d:=fun i x => xy (M i x)) c.call
  refine ⟨_,(Rows.collect g).len,fun i x => (pairPrice _).mono ?_⟩
  exact dominates ((d i x).mpr (Finset.mem_univ x)) (fun y => xy (M i y))

end VertexDecision.Universal.Shear
