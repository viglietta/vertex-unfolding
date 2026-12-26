import Bridge.Verifier

namespace Bridge.Search
open Complexity SingleCut

def searchSize (m : Nat) := 5 * (m+1) * (m+2)

def budget (c k n : Nat) :=
  searchSize (3*n) + powerBound c k (5*n+1)

theorem budget_poly (c k : Nat) : PolynomialBound (budget c k) := by
  have three := (PolynomialBound.constant 3).mul PolynomialBound.identity
  have five := (PolynomialBound.constant 5).mul PolynomialBound.identity
  exact (((PolynomialBound.constant 5).mul (three.add (PolynomialBound.constant 1))).mul
    (three.add (PolynomialBound.constant 2))).add
      ((PolynomialBound.power c k).comp (five.add (PolynomialBound.constant 1)))

theorem storage (rule : Rule) :
    ∃ (D : Machine) (p : Nat → Nat), PolynomialTimeMachine D ∧ PolynomialBound p ∧
    ∀ {bits : Word} {m : Nat} (a z : Masks.Mask m), valid rule bits a = true →
      ∀ x : Masks.Mask m,
        (Accepts D (Verifier.query bits (hinges x)) ↔ valid rule bits x = true) ∧
        ∀ s, Reach (Decision.transition (valid rule bits)) (Decision.start (valid rule bits) a z) s →
          Space.readCode (Masks.decode m) (Space.code (Masks.pack m) s) = s ∧
          (∀ w ∈ Space.code (Masks.pack m) s, w < 2^(m+2)) ∧
          ∀ t, (Space.code (Masks.pack m) s).length * (m+2) +
            (evolve D t (.running (initial D (Verifier.query bits (hinges x))))).tape.size ≤
              p bits.length := by
  obtain ⟨D,time,space,spec⟩ := Verifier.checked rule
  obtain ⟨c,k,limit⟩ := TapeSpace.power_width space
  refine ⟨D,budget c k,time,budget_poly _ _,?_⟩
  intro bits m a z va x
  obtain ⟨mesh,parse,size,_⟩ := (net_iff Rat rule bits a).mp va
  obtain ⟨len,legal⟩ := spec parse size x
  refine ⟨legal.trans (net_iff Rat _ _ _).symm,?_⟩
  intro s reached
  obtain ⟨back,words,each⟩ := (Decision.machine _ _ _).2 s reached
  refine ⟨back,each,?_⟩
  intro t
  have tape := limit (Verifier.query bits (hinges x)) t
  rw [len] at tape
  have mBound := edge_bound rule va
  have mono : searchSize m ≤ searchSize (3*bits.length) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right mBound 1))
      (Nat.add_le_add_right mBound 2)
  exact Nat.add_le_add (Nat.le_trans words mono) tape

end Bridge.Search
