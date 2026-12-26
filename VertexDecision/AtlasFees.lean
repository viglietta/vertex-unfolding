import VertexDecision.AtlasFlagIds
import VertexDecision.AtlasGraphPrep

namespace VertexDecision.Trace.Build.Atlas
open Scan VertexDecision.Array

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option Elab.async false

variable {n m : ℕ} (Q : Fin m → Equation (Fin n)) (d : Tokens)
local notation "U" => Skeleton.Panels (boards Q)
local notation "E" => Skeleton.Arm (boards Q)
local notation "D" => Skeleton.kind (boards Q)

def numberFee (x : ℕ) := x^2+x*(x+1)
def labelsFee (p u e v a : ℕ) :=
  let label := 4*(footprint+a+2)
  let cost := 8*p + u + 2*e
  cost*(label+1) + (2*e+1)*(u+1) + 6*e*patchBudget + v

def prepareTime {T : Type} [DecidableEq T] (b : Book M T) :=
  let p := people Q d
  let h := hinges Q d
  let w := points Q d b
  p.work + h.work + w.work +
    labelsFee (pieces Q).data.length (rawPanels Q d).length (rawArms Q d).length
      (flagCodes Q d b).length (taps Q).data.length

def prepLimit (b : ℕ) :=
  numberFee (9*b) + numberFee (10*b) + numberFee (162*b) +
    labelsFee b (9*b) (10*b) (162*b) (96*b)

theorem within {X : Type} [DecidableEq X] (l : List X) {b : ℕ} (h : l.length ≤ b) :
    (index l).work ≤ numberFee b :=
  (index_work l).trans (Nat.add_le_add (Nat.pow_le_pow_left h _)
    (Nat.mul_le_mul h (Nat.succ_le_succ h)))

theorem prepareTime_le {b : ℕ} (k : panelBudget (n+3*m) ≤ b) :
    prepareTime Q d atlas ≤ prepLimit b := by
  have low : slotCount (n+3*m) ≤ b :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2592004992)).trans k
  have p := (pieces_bound Q).trans k
  have t := (taps_bound Q).trans (Nat.mul_le_mul_left _ low)
  have u : (rawPanels Q d).length ≤ 9*b :=
    (congrArg List.length (rawPanels_eq Q d)).trans_le
      ((panels_bound Q).trans (Nat.mul_le_mul_left _ k))
  have h : (rawArms Q d).length ≤ 10*b :=
    (congrArg List.length (rawArms_eq Q d)).trans_le
      ((arms_bound Q).trans (Nat.mul_le_mul_left _ k))
  have w : (flagCodes Q d atlas).length ≤ 162*b := by
    rw [all_codes,List.length_map]
    exact (flags_bound Q).trans (Nat.mul_le_mul_left _ k)
  have a := @within U (panelEquality Q) (rawPanels Q d) _ u
  have e := @within E (armEquality Q) (rawArms Q d) _ h
  have f := within (flagCodes Q d atlas) w
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a e) f) ?_
  dsimp only [labelsFee]
  gcongr

def boardTime {T : Type} (b : Book M T) :=
  let L := n+3*m
  let x := (flagCodes Q d b).length + (rawArms Q d).length
  patches L + (addresses L).data.length*((schedule Q).length+2) +
    4*(pieces Q).data.length*(footprint+(taps Q).data.length) + x*(x+1)

theorem boardTime_eq : boardTime Q d atlas = gridWork Q := by
  unfold boardTime
  rw [all_codes,List.length_map,rawArms_eq]
  rfl

end VertexDecision.Trace.Build.Atlas
