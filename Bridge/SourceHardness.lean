import Bridge.SourceMachine
import Bridge.TwoTime
import Bridge.PortWrite

namespace Bridge.TwoRows
open Complexity SingleCut
variable (M : Machine) (c k : Nat)

theorem puzzle_poly : PolyTime (fun w => NCLWord.encode (puzzle M c k w)) := by
  have eq : (fun w => NCLWord.encode (puzzle M c k w)) =
      (fun w => PortWrite.writer (SAT.encode (shorter (source M c k w)))) := by
    funext w
    exact (PortWrite.writer_spec _ (Sim.chain_good _ _) (first _ _ _)).symm
  rw [eq]
  exact PortWrite.writer_poly.comp (shorter_poly M c k)

def SignedHard : Prop :=
  ∀ A : Language, TapeSpace.InPSPACE A → ∃ i : Word → NCLWord.Input,
    PolyTime (fun w => NCLWord.encode (i w).2) ∧ ∀ w, A w ↔ (i w).2.canReverse

theorem signed_hard : SignedHard := by
  rintro A ⟨T,⟨_,p,⟨u,v,le⟩,fit⟩,ok⟩
  have larger : TapeSpace.Fits T (powerBound u v) :=
    fun w t => Nat.le_trans (fit w t) (le w.length)
  exact ⟨fun w => ⟨_,puzzle T u v w⟩,puzzle_poly T u v,
    fun w => (ok w).trans (puzzle_iff T u v w larger).symm⟩

theorem language_hard (A : Language) (h : TapeSpace.InPSPACE A) :
    PolyRed A NCLWord.language := by
  obtain ⟨i,time,ok⟩ := signed_hard A h
  exact ⟨_,time,fun w => (ok w).trans (NCLWord.language_encode _).symm⟩

end Bridge.TwoRows
