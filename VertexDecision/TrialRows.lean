import VertexDecision.TrialInput

noncomputable section
namespace VertexDecision.Cap.Outline

open Flare DiskSection DiskMap
variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool)
variable [Fintype P] [Fintype T]
variable (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))

abbrev Records (V P B U : Type) (sel : Nonroot r → Fin 3) :=
  Alg.Data (Vertex V P sel) B (UnitDisk P sel) (SurfaceE P sel) (CoreF U P sel)

variable (b : Records V P B U sel)
variable (rim : b.rim = socket sel)
variable (h : b.Listed (L.coreUses special sel order C count))

include rim in
omit [Fintype P] [Fintype T] in
theorem recorded_location (d : UnitDisk P sel) :
    b.location d = onDisk sel b.printer.order d := by
  funext i
  cases i with
  | inl k => simp only [Alg.Data.location,rim]; rfl
  | inr u => rfl

include h rim in
theorem recorded_row (g : IndexF U P sel) (v : SurfaceV V P B sel) :
    v ∈ b.outputRow g ↔ L.shellUses special sel order b.printer.order C count g v := by
  rcases g with f|⟨d,p⟩
  · have e : Alg.keep = original (V:=V) (B:=B) (P:=P) sel :=
      funext fun u => by cases u <;> rfl
    rw [L.shell_original]
    simp only [Alg.Data.outputRow,List.mem_map,h.exact,e]
  · rw [L.shell_added]
    simp only [Alg.Data.outputRow,List.mem_map,cycle_has,recorded_location sel b rim]

include h rim in
theorem recorded_once (g : IndexF U P sel) : (b.outputRow g).Nodup := by
  rcases g with f|⟨d,p⟩
  · have e : Alg.keep = original (V:=V) (B:=B) (P:=P) sel :=
      funext fun u => by cases u <;> rfl
    rw [Alg.Data.outputRow,e]
    exact (h.once f).map (original_inj sel)
  · rw [Alg.Data.outputRow,recorded_location sel b rim]
    apply (simple p).1.map
    intro i j eq
    exact (Glue.disjoint_places _ (mount_disjoint sel b.printer.order) (Sum.inl.inj eq)).2

end VertexDecision.Cap.Outline
