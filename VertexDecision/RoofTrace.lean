import VertexDecision.GridTrace

namespace VertexDecision.Scan
open Cap Cap.Patch Cap.Patch.Select Cap.Pins
set_option synthInstance.maxSize 16384

variable {V T P B : Type} {j : T} {sel : Nonroot j → Fin 3}
variable [DecidableEq (Ordinary P sel)] (n : ℕ) (H W : Header V T P)
    (base : B → Space) (depth : ℚ) (fixed : Join j P → Triangle V T P)
    (rows : List (GridSweep.Check (Ordinary P sel) (Join j P)))
    {m : ℕ} (q : Recipe V T P (Ordinary P sel) m)

def charged : Roof V P B sel × ℕ :=
  let p := 20*(n+1)
  let o := H.switches q p
  let cuts := timed (q.reserved p) (q.extract p o) q.steps
  let patch (i : Ordinary P sel) (t : Fin (rows.length+1)) : PatchUnit :=
    ⟨W.base q p o i,cuts.1 i,W.top + W.r*(t.val+1:ℚ)/((↑(rows.length+1):ℚ)+1),(q.tri i).c.isLeft,W.r⟩
  let table : GridSweep.Data (Ordinary P sel) (Join j P) (rows.length+1) :=
    ⟨W.base q p o,fun i r => (patch i r).apex,W.triangle q p ∘ fixed⟩
  let τ := table.timed rows ⟨0,Nat.succ_pos _⟩ q.steps
  let top : V ⊕ Fin 3 × Disk T P (Ordinary P sel) → Space := fun
    | .inl i => W.location q p (.inl i)
    | .inr (i,d) => match Patch.read d with
      | .inl a => W.location q p (.inr (i,a))
      | .inr (l,c) => (patch c (τ.1 c)).clip depth l i
  (⟨o,Sum.elim top base⟩,cuts.2+τ.2)

theorem charged_ok :
    let b := charged n H W base depth fixed rows q
    b.1 = paint n H W base depth fixed rows q rows.length ∧
    b.2 ≤ q.steps.length*(8*(q.tiles.length+q.corners.length+5*q.steps.length)^2) +
      107*((rows.length+1)*rows.length*q.steps.length) := by
  let p := 20*(n+1)
  let o := H.switches q p
  let Y := W.table q p o fixed (rows.length+1)
  let init : Fin (rows.length+1) := ⟨0,Nat.succ_pos _⟩
  have c := Y.timed_ok rows init q.steps
  have d := timed_size (q.reserved p) (q.extract p o) q.steps
  have l : (q.reserved p).length = q.tiles.length+q.corners.length := by simp [Recipe.reserved]
  rw [l] at d
  simp only [charged,timed_ok]
  constructor
  · unfold paint
    dsimp only
    congr 1
    ext x : 1
    rcases x with (v|⟨i,d⟩)|b
    · rfl
    · simp only [Header.core,Header.upper,Sum.elim_inl]
      cases Patch.read d with
      | inl a => rfl
      | inr v =>
        rcases v with ⟨l,f⟩
        exact congrArg (fun v => (W.patch q p o f v).clip depth l i) (congrFun c.1 f)
    rfl
  · exact Nat.add_le_add d ((c.2.trans (by rw [GridSweep.calls_eq])).le)

end VertexDecision.Scan
