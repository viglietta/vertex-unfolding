import VertexDecision.AtlasCodes

namespace VertexDecision.Trace.Build.Atlas

theorem seek_only {X : Type} (f : X → Bool) (l : List X) (v : X)
    (inL : v ∈ l) (spec : ∀ x ∈ l, f x ↔ x = v) :
    (seek f l).1 = some v := by
  rw [(seek_eq _ _).1]
  induction l with
  | nil => simp at inL
  | cons x xs ih =>
    rw [List.find?_cons]
    have t := spec x List.mem_cons_self
    cases e : f x
    · have g : v ≠ x := fun k => Bool.false_ne_true (e.symm.trans (t.mpr k.symm))
      exact ih ((List.mem_cons.mp inL).resolve_left g)
        (fun y h => spec y (List.mem_cons_of_mem _ h))
    · exact congrArg some (t.mp e)

noncomputable section
open Flare Cap Tilt Lock VertexDecision.Array Scan
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option Elab.async false
attribute [local instance] Library.lab Library.test Library.rods

variable {m n : ℕ} (Q : Fin m → Equation (Fin n))
local notation "A" => printKit Q
local notation "U" => Skeleton.Panels (boards Q)
local notation "R" => Kit.Flag (printKit Q)


theorem next_key (x : R) :
    (seek (atlas.after (label Q x.1) (key Q x))
      (atlas.corners (label Q x.1))).1 = some (key Q ((A).turn x)) := by
  apply seek_only
  · exact (token_at Q _ _).mpr ⟨(A).turn x,rfl,rfl⟩
  intro y hy
  obtain ⟨z,h,rfl⟩ := (token_at Q _ _).mp hy
  have k : (A).turn x = z ↔ atlas.after (label Q x.1) (key Q x) (key Q z) := by
    rw [after_eq]
    simp only [atlas,label,key,Equiv.symm_apply_apply,h,true_and]
  rw [← k]
  exact ⟨fun e => congrArg (key Q) e.symm,
    fun e => ((address Q z ((A).turn x)).mp ⟨congrArg (ident Q) h,e⟩).symm⟩

theorem prior_key (x : R) :
    (seek (atlas.before (label Q x.1) (key Q x))
      (atlas.corners (label Q x.1))).1 = some (key Q ((A).turn.symm x)) := by
  apply seek_only
  · exact (token_at Q _ _).mpr ⟨(A).turn.symm x,rfl,rfl⟩
  intro y hy
  obtain ⟨z,h,rfl⟩ := (token_at Q _ _).mp hy
  have k : (A).turn.symm x = z ↔ atlas.before (label Q x.1) (key Q x) (key Q z) := by
    rw [before_eq]
    simp only [atlas,label,key,Equiv.symm_apply_apply,h,true_and]
  rw [← k]
  exact ⟨fun e => congrArg (key Q) e.symm,
    fun e => ((address Q z ((A).turn.symm x)).mp ⟨congrArg (ident Q) h,e⟩).symm⟩

end
end VertexDecision.Trace.Build.Atlas
