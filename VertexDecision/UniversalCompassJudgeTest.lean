import VertexDecision.UniversalShearPin
import VertexDecision.UniversalCompassLocal

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.Compass
open Cap Cap.Pins Tilt
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}
  {M C : ∀ i, R i → Tilt.P2} {u : ∀ i, U i} {x y z : ∀ i, R i}
  {P : ∀ i, (a i).Ancestry}


variable {φ ψ : A → Prop}
def Test (w : A → Word) (φ : A → Prop) : Prop := Bit w fun i => decide (φ i)

theorem of_iffT {b : A → Bool} (p : Bit w b) (h : ∀ i, b i = true ↔ φ i) :
    Test w φ := by
  refine p.change fun i => ?_
  congr 1
  exact Bool.eq_iff_iff.mpr ((h i).trans decide_eq_true_iff.symm)

theorem Test.rewrite (p : Test w φ) (h : ∀ i, φ i ↔ ψ i) : Test w ψ := by
  rw [show ψ = φ from (funext fun i => propext (h i)).symm]
  exact p

theorem Test.conj (p : Test w φ) (q : Test w ψ) : Test w fun i => φ i ∧ ψ i :=
  of_iffT (band p q) fun _ => by simp

theorem Test.disj (p : Test w φ) (q : Test w ψ) : Test w fun i => φ i ∨ ψ i :=
  of_iffT (bor p q) fun _ => by simp

theorem Test.neg (p : Test w φ) : Test w fun i => ¬ φ i :=
  of_iffT (bneg p) fun _ => by simp

theorem Test.imp (p : Test w φ) (q : Test w ψ) : Test w fun i => φ i → ψ i :=
  (p.neg.disj q).rewrite fun _ => imp_iff_not_or.symm

section
variable {X : A → Type} [∀ i, Fintype (X i)] {l : ∀ i, X i ≃ Fin (Fintype.card (X i))}
    {E : ∀ i, X i → Word} {p : ∀ i, X i → Prop}

theorem someT (s : Names w E l)
    (t : ∀ {B : Type} {b : B → Word} (j : B → A) (x : ∀ i, X (j i)),
      Fast b (fun i => w (j i)) → Fast b (fun i => E (j i) (x i)) →
        Test b fun i => p (j i) (x i)) :
    Test w fun i => ∃ x, p i x := by
  have m := Rows.any s.rows (d:=fun i x => decide (p i x)) t
  exact of_iffT m fun _ => by simp [List.any_eq_true,order_all]

theorem everyT (s : Names w E l)
    (t : ∀ {B : Type} {b : B → Word} (j : B → A) (x : ∀ i, X (j i)),
      Fast b (fun i => w (j i)) → Fast b (fun i => E (j i) (x i)) →
        Test b fun i => p (j i) (x i)) :
    Test w fun i => ∀ x, p i x :=
  (someT s (p:=fun i x => ¬p i x) (fun j x h y => (t j x h y).neg)).neg.rewrite
    fun _ => by simp

omit [∀ i, Fintype (X i)] in
theorem equalT {x y : ∀ i, X i} (inj : ∀ i, Function.Injective (E i))
    (p : Fast w fun i => E i (x i)) (q : Fast w fun i => E i (y i)) :
    Test w fun i => x i = y i :=
  of_iffT (p.eq q) fun i => by simp [(inj i).eq_iff]
end

end VertexDecision.Universal.Compass
