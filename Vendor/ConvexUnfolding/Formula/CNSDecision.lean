module

public import ConvexUnfolding.Formula.CNSCookLevin
public import ConvexUnfolding.Machines.PositiveCounting

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. The literal CNS source's decision support, with its declared
finite witness domain and actual registered NP-hardness. -/

@[expose] public section
namespace ConvexUnfolding.BinarySource
open Complexity ConvexUnfolding.MachineCounting ConvexUnfolding.CountingBridge

theorem count_positive_iff (bits : Word) :
    0 < count bits ↔ ∃ s : Source, parse bits=some s ∧
      ∃ w : Word, w.length=s.variables ∧ satWordCheck s.clauses w=true := by
  cases hp : parse bits with
  | none => simp [count,hp]
  | some s => simp [count,hp,countWords_pos_iff]

theorem cns_positive_npHard : NPHard (fun bits => 0 < count bits) :=
  sharpPHard_positive_npHard CookLevin.cns_sharpPHard

end ConvexUnfolding.BinarySource
