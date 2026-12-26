import Bridge.SimRows
import Bridge.SimPort
import Bridge.Ladder
import Bridge.TwoRun

namespace Bridge.TwoRows
open Complexity SAT ThreeSAT SingleCut SourceFlip
set_option maxHeartbeats 700000

open ChainThreeSAT (chainCNF chainCNF_sound decoded_below_length)
variable (n : Nat) (I F : CNF)

abbrev triple (f : CNF) := chainCNF (SAT.encode f).length f

theorem long_enough : 3 < (SAT.encode (system n I F)).length :=
  decoded_below_length (SAT.decode_encode _) [neg 0,pos 3]
    (by simp [system,controls]) (pos 3) (by simp)

theorem first : evalCNF (PortWrite.start (triple (system n I F))) (triple (system n I F)) = true :=
  Ladder.initial (decoded_below_length (SAT.decode_encode _)) (cold n I F)

def problem : Instance (PortWrite.n (triple (system n I F))) :=
  PortWrite.input _ (Sim.chain_good _ _) (first n I F)

theorem restrict {f : CNF} {x y : Assignment} (h : Reach (Step (triple f)) x y) :
    Reach (Step f) x y := by
  apply Reach.lift id _ h
  rintro a b ⟨u,v,d⟩
  exact .single ⟨chainCNF_sound _ f a u,chainCNF_sound _ f b v,d⟩

theorem simulate {P : Prop} {E : Assignment → Prop}
    (R : Reading n I F E P) (bi : CNFBelow n I) (bf : CNFBelow (2*n) F)
    (hn : 1 < n) (rows : Nat → Assignment) (init : evalCNF (rows 0) I = true)
    (step : ∀ t, Next n F (rows t) (rows (t+1))) (yes : P → ∃ t, rows t 1 = true) :
    (problem n I F).canReverse ↔ P := by
  have big := long_enough n I F
  have pos : 0 < (SAT.encode (system n I F)).length := by omega
  refine (Sim.port_iff _ (Sim.chain_good _ _) (first n I F) (Ladder.heads_below _ pos)).trans ?_
  constructor
  · rintro ⟨z,h,mark⟩
    exact sound R (Ladder.heads_below _ big) (chainCNF_sound _ _ _ (first n I F)) (restrict h) mark
  · intro h
    obtain ⟨t,ht⟩ := yes h
    obtain ⟨z,path,on⟩ := run bi bf hn rows init step t ht
    obtain ⟨v,p,eq⟩ := Ladder.lift (decoded_below_length (SAT.decode_encode _)) (cold n I F) path
    exact ⟨v,p,(eq 0 pos).trans on⟩

open Sim
variable (M : Machine) (c k : Nat) (w : Complexity.Word)

def puzzle := problem (size M (width c k w)) (initFormula M c k w) (formula M c k w)

theorem puzzle_iff (fit : TapeSpace.Fits M (powerBound c k)) :
    (puzzle M c k w).canReverse ↔ Accepts M w := by
  have reading : Reading (size M (width c k w)) (initFormula M c k w) (formula M c k w)
      (eventual M (width c k w)) (Accepts M w) :=
    ⟨eventual_ext M _,fun x => init_iff M c k w x fit,step_iff M c k w,bit_eventual M _⟩
  exact simulate _ _ _ reading (init_bound M c k w) (formula_bound M c k w)
    (one_lt_size M _) (rowAt M _ w) (init_sat M c k w)
    (fun t => step_sat M c k w t) (row_accepts M c k w fit)

end Bridge.TwoRows
