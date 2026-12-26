import VertexDecision.DiskTrimShell
import VertexDecision.SurfaceEuler

noncomputable section
namespace VertexDecision.DiskSection.Trim

set_option maxRecDepth 5000 in
theorem flags (g : Fin 3) : Flags.size (has g) = 159 := by
  rw [Flags.index]
  have c (f) : Flags.mass (has g f) = (cycle g f).length :=
    Flags.list _ _ (cycle_simple g f).1 (fun x => (cycle_has g f x).symm)
  simp only [c]
  have h : ∀ g : Fin 3, ∑ f, (cycle g f).length = 159 := by decide
  exact h g

end VertexDecision.DiskSection.Trim

namespace VertexDecision.Cap.Outline
open DiskSection Flare
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

variable {V T P B U : Type} {r : T}
    (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (chart : Chart P sel)
    [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (g : UnitDisk P sel → Fin 3)
    [Fintype V] [Fintype B] [Fintype U]

local notation "Use" => L.shellUses special sel order chart C count
local notation "Core" => L.coreUses special sel order C count
local notation "Use26" => L.trimUses special sel order chart C count g

theorem trim_flags :
    Flags.size Use26 = Flags.size Core + Fintype.card (UnitDisk P sel) * 159 := by
  rw [Flags.split]
  congr 1
  · rw [Flags.split_right]
    exact (congrArg (Nat.add _) (Flags.none _ (fun _ _ h => h))).trans (Nat.add_zero _)
  apply Flags.product
  intro d
  rw [← Trim.flags (g d)]
  exact Flags.map _ _ (fun _ => trimPoint sel chart d)
    (fun _ _ _ e => (trimPoint_inj sel chart e).2) (fun _ _ => Iff.rfl)

theorem shell_flags :
    Flags.size Use = Flags.size Core + Fintype.card (UnitDisk P sel) * 171 := by
  rw [Flags.split]
  congr 1
  · exact Flags.map _ _ (fun _ => original sel) (fun _ => original_inj sel)
      (L.shell_original special sel order chart C count)
  apply Flags.product
  intro d
  rw [← Flags.disk]
  exact Flags.map _ _ (fun _ => onDisk sel chart d)
    (fun _ _ _ e => (Glue.disjoint_places _ (mount_disjoint sel chart) (Sum.inl.inj e)).2)
    (L.shell_added special sel order chart C count d)

theorem trim_flags_delta :
    Flags.size Use26 + 12 * Fintype.card (UnitDisk P sel) = Flags.size Use := by
  rw [L.trim_flags,L.shell_flags]
  omega

omit [Fintype V] [Fintype B] in
theorem trim_faces_delta :
    Fintype.card (TrimF U P sel) + 4 * Fintype.card (UnitDisk P sel) =
      Fintype.card (IndexF U P sel) := by
  change Fintype.card (CoreF U P sel ⊕ UnitDisk P sel × Trim.Panel) + _ =
    Fintype.card (CoreF U P sel ⊕ UnitDisk P sel × DiskMap.Panel)
  have step (X D : Type) [Fintype X] [Fintype D] :
      Fintype.card (X ⊕ D × Trim.Panel) + 4 * Fintype.card D =
        Fintype.card (X ⊕ D × DiskMap.Panel) := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Trim.count.1,
      Fintype.card_prod,DiskMap.count.1]
    omega
  exact step _ _

omit [Fintype U] in
theorem trim_vertices_delta :
    Fintype.card (TrimV V P B sel) + 2 * Fintype.card (UnitDisk P sel) =
      Fintype.card (SurfaceV V P B sel) := by
  change Fintype.card ((Vertex V P sel ⊕ B) ⊕ UnitDisk P sel × Option (Fin 26)) + _ =
    Fintype.card ((Vertex V P sel ⊕ UnitDisk P sel × Option (Fin 28)) ⊕ B)
  have step (X D : Type) [Fintype X] [Fintype D] :
      Fintype.card ((X ⊕ B) ⊕ D × Option (Fin 26)) + 2 * Fintype.card D =
        Fintype.card ((X ⊕ D × Option (Fin 28)) ⊕ B) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
    omega
  exact step _ _

end VertexDecision.Cap.Outline
