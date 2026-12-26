import Bridge.TotalSpace
import Bridge.Controller
import Bridge.ExchangeScan
import Bridge.Restart

namespace Bridge.Execution
open SingleCut Complexity Wire TotalSpace

def initialCode (r : Rule) (w : Word) := Controller.encode (start r w)

def gate (r : Rule) (bits : Word) (a b : Masks.Mask (Width bits)) : Bool :=
  test r bits a && test r bits b && ExchangeScan.scan (hinges a) (hinges b)

theorem gate_eq (r : Rule) (bits : Word) : gate r bits = Masks.edge (test r bits) :=
  funext fun a => funext fun b => ExchangeScan.edge r bits a b

def advance (r : Rule) (w : Word) := Controller.step (gate r (base w))

def readAnswer (w : Word) := Controller.halt (Width (base w))

def Path (r : Rule) (w : Word) := Reach (fun a b => advance r w a = b) (initialCode r w)

theorem finishes (r : Rule) (w : Word) :
    ∃ z, Path r w z ∧ readAnswer w z = some (Binary.run r w) := by
  refine ⟨Controller.encode (m := Width (base w)) (.done (Binary.run r w),[]),?_,
    Controller.halt_iff.mpr rfl⟩
  unfold Path advance initialCode
  rw [gate_eq]
  exact Controller.forward (start_good r w) (returns r w)

theorem correct {r : Rule} {w z : Word} {b : Bool}
    (path : Path r w z) (last : readAnswer w z = some b) : b = Binary.run r w := by
  obtain ⟨u,p,q⟩ := finishes r w
  exact Controller.unique (e := gate r (base w)) path p last q

theorem bounded (r : Rule) :
    ∃ (D : Machine) (p : Nat → Nat), PolynomialTimeMachine D ∧ PolynomialBound p ∧
    ∀ w : Word, ∀ x : Masks.Mask (Width (base w)),
      (Accepts D (pairWords (base w) (hinges x)) ↔ test r (base w) x = true) ∧
      ∀ z, Path r w z → ∀ t,
        let m := Width (base w)
        let front := z.take (10*(m+2))
        w.length + z.length +
          (evolve D t (.running (initial D (pairWords (base w) (hinges x))))).tape.size +
          (front.length + (Controller.rewriteBlock (gate r (base w)) front).length) ≤ p w.length := by
  obtain ⟨D,p,fast,poly,spec⟩ := TotalSpace.storage r
  have buffer := (PolynomialBound.constant 25).mul
    (((PolynomialBound.constant 3).mul PolynomialBound.identity).add (PolynomialBound.constant 2))
  refine ⟨D,fun n => p n + 25*(3*n+2),fast,poly.add buffer,?_⟩
  intro w x
  obtain ⟨_,accept,cost⟩ := spec w
  refine ⟨accept x,?_⟩
  intro z path t
  unfold Path advance initialCode at path
  rw [gate_eq] at path
  obtain ⟨s,hs,hz⟩ := Controller.backward (e := Masks.edge (test r (base w)))
    (start_good r w) path
  have limit := (cost s hs).2.2 x t
  have buf := Controller.buffers (gate r (base w)) z
  have sz : Width (base w) ≤ 3*w.length := Nat.mul_le_mul_left 3 (base_length w)
  dsimp only
  apply Nat.add_le_add _ (Nat.le_trans buf (Nat.mul_le_mul_left 25 (Nat.add_le_add_right sz 2)))
  rw [hz,Controller.length_encode]
  exact limit

abbrev Implementation (r : Rule) := Restart.Passes (initialCode r) (advance r) readAnswer

theorem membership (r : Rule) (impl : Implementation r) :
    TapeSpace.InPSPACE (Binary.language r) :=
  impl.space (f := Binary.run r) (finishes r)

end Bridge.Execution
