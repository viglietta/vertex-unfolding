import VertexDecision.Pipeline
import VertexDecision.WordCosts
import VertexDecision.ShiftedResult

noncomputable section
namespace VertexDecision.Binary
open Trace.Build
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 230000
set_option Elab.async false

variable {a : Atlas.Data} (h : a.Agrees) (d : Constants) (x : Word)

def translate : Word × ℕ :=
  let p := pipeline h d (parse x).2
  let w := table p.1
  (w,parseCost x+p.2+w.length)

def forwardBase (d : Constants) :=
  28 + (timeBase d + storageBase + Atlas.inputBase) + 4*fileBase d

theorem translate_eq : (translate h d x).1 = lower d x := by
  dsimp only [translate]
  rw [pipeline_eq]
  exact congrArg table (storedRun_ok d (parse x).2).1

theorem translate_steps (r : Ready d) :
    (translate h d x).2 ≤ forwardBase d*(x.length+2)^46 := by
  have i := input_length x
  have j := (Atlas.readout_ok (parse x).2 h).2
  have s := (storedRun_ok d (parse x).2).2
  have l : (inputLength (parse x).2)^6 ≤ (x.length+2)^44 :=
    (Nat.pow_le_pow_left i 6).trans (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨_,_,w,e⟩ := lower_ok r.correct x
  have k : (pipeline h d (parse x).2).2 ≤
      (timeBase d+storageBase+Atlas.inputBase)*(x.length+2)^44 := by
    rw [pipeline_eq,add_mul,add_mul]
    exact Nat.add_le_add (s.trans (Nat.add_le_add w (Nat.mul_le_mul_left _ l)))
      (j.trans (Nat.mul_le_mul_left _ l))
  have b := translate_eq h d x
  change parseCost x + (pipeline h d (parse x).2).2 + (translate h d x).1.length ≤ _
  rw [b]
  exact add_costs (parse_bound x) k e (by decide) (by decide)

end VertexDecision.Binary
