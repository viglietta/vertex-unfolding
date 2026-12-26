import VertexDecision.StoredAssembly
import VertexDecision.BothDirections

noncomputable section
namespace VertexDecision.Trace.Build
open RealSystem Cap Scan VertexDecision.Array
open scoped Classical
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 120000

variable {V : Type} [Fintype V] [Enumeration V]

def storedRun (d : Constants) (t : ETR.Formula V) : Table × ℕ :=
  let Q := (Reduction.generate t).equations
  let x := front t d
  let y := storedAssembly (boardPins Q) (flagId Q) (armId Q)
    x.1.1 x.1.2.1 x.1.2.2 d.bits (area (inputLength t))
  (y.1,x.2+y.2)

def storageBase := recordBudget (45*1) * area 1^3

theorem storage_growth {s : ℕ} (h : 1 ≤ s) :
    recordBudget (45 * area s) ≤ storageBase*s^6 := by
  have e := Nat.mul_le_mul_left (recordBudget (45*1)) (Nat.pow_le_pow_left (area_growth h) 3)
  rw [mul_pow,← pow_mul,← mul_assoc] at e
  exact Nat.le_trans (record_growth (positive_area s)) e

private theorem duo {a b c d : ℕ} (x : ℕ) (u : a ≤ b+c) (v : c ≤ d) :
    x+a ≤ x+b+d := by omega

theorem boardStore_ok {n m : ℕ} (Q : Fin m → Equation (Fin n))
    (C M : (printKit Q).Flag → Tilt.P2) (F : (boards Q).Panels → Tilt.P2)
    (u s : ℕ) (pos : 1 ≤ s) (h : Fintype.card (printKit Q).Flag + 27 ≤ 45*area s) :
    let a := storedAssembly (boardPins Q) (flagId Q) (armId Q) C M F u (area s)
    let b := assembled (boardPins Q) (flagId Q) (armId Q) C M F u (area s)
    a.1 = b.1 ∧ a.2 ≤ b.2 + storageBase*s^6 := by
  have p := storedAssembly_agrees (boardPins Q) (flagId Q) (armId Q) C M F u (area s)
  have q := (recordBudget_mono ((Nat.le_add_right _ 27).trans h)).trans (storage_growth pos)
  exact ⟨p.1, p.2.trans (Nat.add_le_add_left q _)⟩

theorem storedRun_ok (d : Constants) (t : ETR.Formula V) :
    (storedRun d t).1 = (run d t).1 ∧
    (storedRun d t).2 ≤ (run d t).2 + storageBase*(inputLength t)^6 := by
  let Q := (Reduction.generate t).equations
  let x := front t d
  have h := boardStore_ok Q x.1.1 x.1.2.1 x.1.2.2 d.bits (inputLength t) (Nat.succ_pos _)
    (count_by_length t).2
  dsimp only [storedRun,run]
  exact ⟨h.1,duo x.2 h.2 le_rfl⟩

end VertexDecision.Trace.Build

namespace VertexDecision.Binary
open Trace.Build

def storedLower (d : Constants) (x : Word) : Word × ℕ :=
  let t := parse x
  let z := storedRun d t.2
  (table z.1,z.2+(atlasResult t.2).2)

theorem storedLower_ok (d : Constants) (x : Word) :
    (storedLower d x).1 = lower d x ∧
    (storedLower d x).2 ≤ work d x + storageBase*(x.length+2)^6 := by
  have h := storedRun_ok d (parse x).2
  refine ⟨congrArg table h.1,?_⟩
  unfold work lowerWork
  rw [Nat.add_right_comm]
  exact Nat.add_le_add_right
    (h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (input_length x) _)) _)) _

theorem stored_forward {d : Constants} (r : Ready d) (x : Word) :
    let out := storedLower d x
    restricted out.1 ∧ (sat x ↔ unfolds out.1) ∧
    out.1.length ≤ 4*fileBase d*(x.length+2)^46 ∧
    out.2 ≤ (timeBase d + atlasBase + storageBase)*(x.length+2)^44 := by
  have h := storedLower_ok d x
  have a := forward r x
  dsimp only
  rw [h.1,add_mul (timeBase d + atlasBase)]
  exact ⟨a.promise,a.equivalent,a.size,h.2.trans (Nat.add_le_add a.steps
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))))⟩

end VertexDecision.Binary
