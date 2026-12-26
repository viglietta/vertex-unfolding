import Blooming.SearchDrawing

namespace Bloom.Search.Binary
open Target Bridge Complexity
variable {n : Nat}

def ask (solver : Word → Bool) : Solver :=
  fun _ d b => solver (question d b)

theorem ask_exact {solver : Word → Bool} (sound : ∀ w, solver w = true ↔ Language w) :
    Exact (ask solver) := by
  intro n d b
  exact (sound _).trans (language_iff ..)

def controlLimit (k : Nat) := 5*(k+1)*(k+2) + 25*(k+2)
def footprint (w : Word) (m : Nat) (e : Pose m → Pose m → Bool) :=
  let u := w.take (10*(m+2))
  w.length + (u.length + (Controller.rewriteBlock e u).length)

theorem control_bound (d : Drawing n) (mode : Mode) (solve : Solver) (w : Word)
    (h : Run solve d.packet mode w) :
    footprint w n (adjacent solve d.packet mode) ≤ controlLimit d.word.length := by
  have v := Nat.le_trans (drawing_header d).1 (drawing_header d).2
  apply Nat.le_trans (workspace solve d.packet mode w h)
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.add_le_add_right v 1))
      (Nat.add_le_add_right v 2)) (Nat.mul_le_mul_left 25 (Nat.add_le_add_right v 2))

theorem query_poly : PolynomialBound queryLimit :=
  PolynomialBound.identity.add
    ((((PolynomialBound.constant 1090).mul PolynomialBound.identity).add
      (PolynomialBound.constant 170)).mul
        (((PolynomialBound.constant 13).mul PolynomialBound.identity).add
          (PolynomialBound.constant 18)))

theorem control_poly : PolynomialBound controlLimit :=
  let a := PolynomialBound.identity.add (PolynomialBound.constant 1)
  let b := PolynomialBound.identity.add (PolynomialBound.constant 2)
  (((PolynomialBound.constant 5).mul a).mul b).add ((PolynomialBound.constant 25).mul b)

theorem oracle_upper {solver : Word → Bool} (exactness : ∀ w, solver w = true ↔ Language w)
    (d : Drawing n) (mode : Mode) :
    (∃ w, Run (ask solver) d.packet mode w ∧
      Controller.halt n w = some (decidePath (ask solver) d.packet mode)) ∧
    (decidePath (ask solver) d.packet mode = true ↔ Wins d mode) ∧
    ∀ w, Run (ask solver) d.packet mode w →
      ∀ s i b, b ∈ query d.packet.tree mode s i →
        footprint w n (adjacent (ask solver) d.packet mode) +
          (question d.packet.data b).length ≤ controlLimit d.word.length + queryLimit d.word.length := by
  exact ⟨⟨_, returns _ _ _, Controller.halt_iff.mpr rfl⟩,
    decide_iff (ask_exact exactness) d.correct mode,
    fun w h s i b hb => Nat.add_le_add (control_bound d mode _ w h) (drawing_size d mode s i b hb)⟩

def budget (c k l : Nat) :=
  l + controlLimit l + queryLimit l + powerBound c k (queryLimit l)

theorem budget_poly (c k : Nat) : PolynomialBound (budget c k) :=
  ((PolynomialBound.identity.add control_poly).add query_poly).add
    ((PolynomialBound.power c k).comp query_poly)

theorem with_verifier (realDecision : TapeSpace.InPSPACE Language) :
    ∃ (M : Machine) (p : Nat → Nat), TapeSpace.PolynomialSpaceMachine M ∧ PolynomialBound p ∧
    ∀ {j : Nat} (d : Drawing j) (mode : Mode),
      (decidePath semantics d.packet mode = true ↔ Wins d mode) ∧
      ∀ w, Run semantics d.packet mode w → ∀ s i b, b ∈ query d.packet.tree mode s i →
        let u := question d.packet.data b
        (Accepts M u ↔ semantics j d.packet.data b = true) ∧
        ∀ t, d.word.length + footprint w j (adjacent semantics d.packet mode) + u.length +
          (evolve M t (.running (Complexity.initial M u))).tape.size ≤ p d.word.length := by
  obtain ⟨M,space,spec⟩ := realDecision
  obtain ⟨c,k,fit⟩ := TapeSpace.power_width space
  refine ⟨M,budget c k,space,budget_poly _ _,?_⟩
  intro j d mode
  refine ⟨decide_iff semantics_exact d.correct mode,?_⟩
  intro w h s i b hb u
  have sz : u.length ≤ queryLimit d.word.length := drawing_size d mode s i b hb
  refine ⟨(spec u).symm.trans ((language_iff _ _).trans (semantics_exact j _ _).symm),?_⟩
  intro t
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl _) (control_bound d mode _ w h)) sz)
    (Nat.le_trans (fit u t) (powerBound_mono c k sz))

end Bloom.Search.Binary
