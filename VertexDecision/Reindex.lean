import VertexDecision.DiskExtract

noncomputable section
namespace VertexDecision.Shell
open Flare

theorem Clear.reindex {U E D : Type} {u : Fintype U} {e : Fintype E}
    {M δ : ℝ} {walls : Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {s : E}
    (a : @Clear U E D u e M δ walls rim s) (i : Fintype E) :
    @Clear U E D u i M δ walls rim s := by
  rwa [Subsingleton.elim i e]

theorem range_bound {U E : Type} {u : Fintype U} {e : Fintype E}
    {M δ t : ℝ} (a : 2*M*@range U E u e δ ≤ t) (i : Fintype E) :
    2*M*@range U E u i δ ≤ t := by
  rwa [Subsingleton.elim i e]

end VertexDecision.Shell
