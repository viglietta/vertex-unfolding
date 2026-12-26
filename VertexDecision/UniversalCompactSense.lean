import VertexDecision.UniversalTileTimeSense

noncomputable section
namespace VertexDecision.Universal.Compact
open Flare Fabric
open VertexDecision.Array (Equation)
open Wire (Sheet)
open scoped Classical

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 16384
set_option Elab.async false

private theorem direction {k i : Fin 4} {b : Bool} {j : Option Bool}
    (axis : Regular.axis i = Tines.ray (Regular.pose k false) j)
    (frame : Regular.pose i b = Tines.transform (Regular.pose k false) j) :
    b = decide (i = k + 3) := by
  let d : Option Bool → Fin 4 := fun a => a.elim 0 (fun x => if x then 3 else 1)
  have eq : i = k + d j := by
    apply Regular.independent
    rw [axis]
    rcases j with _|(_|_) <;> fin_cases k <;>
      norm_num [d,Tines.ray,Regular.pose,hand,Regular.axis,Regular.spin,Regular.turn,Fin.reduceAdd]
  subst i
  have u := congrArg Ten.World.Pose.u frame
  rcases j with _|(_|_) <;> fin_cases k <;> cases b <;>
    first
    | decide
    | norm_num [Tines.transform,Tines.frame,d,Regular.pose,hand,Regular.axis,Regular.spin,
        Regular.turn,Fin.reduceAdd] at u

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {sense : Sheet u h Q → Bool}

theorem rotated (ok : TileTime.Compatible sense) (bad : ¬ Regular.simple h v) :
    ∃ i : Fin 4, Regular.mask sense v i = some false ∧
      Regular.mask sense v (i+1) = some false ∧
      Regular.mask sense v (i+2) = none ∧ Regular.mask sense v (i+3) = some true := by
  let k := TileTime.stem (TileTime.present h v)
  have vacant : k+2 = TileTime.missing (TileTime.present h v) :=
    (show ∀ t : Fin 4, t+2+2 = t by decide) _
  have gap : ¬ Regular.reaches h v (k+2) := by
    rw [vacant]
    exact of_decide_eq_false (TileTime.gap (TileTime.vacancy bad))
  have value (i : Fin 4) (ne : i ≠ k+2) :
      Regular.mask sense v i = some (decide (i = k+3)) := by
    have r : Regular.reaches h v i := by
      by_contra z
      exact ne ((TileTime.only (p:=TileTime.present h v) (j:=i) (decide_eq_false z)
        (by simpa [TileTime.present,Regular.simple] using bad)).symm.trans vacant.symm)
    obtain ⟨⟨e,f⟩,a⟩ := r
    change Regular.Arrives v i e f at a
    obtain ⟨j,ax,w⟩ := (TileTime.table bad a).mpr (ok _ e f bad a.1)
    exact (Regular.use_side sense a).trans (congrArg some (direction ax w))
  refine ⟨k,?_,?_,?_,?_⟩
  · rw [value k (by omega),decide_eq_false (by omega)]
  · rw [value (k+1) (by omega),decide_eq_false (by omega)]
  · rw [Regular.mask,dite_eq_right gap]
  rw [value (k+3) (by omega),decide_eq_true rfl]

end VertexDecision.Universal.Compact
