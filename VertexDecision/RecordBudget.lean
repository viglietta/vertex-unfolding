import VertexDecision.RecordOutput
import VertexDecision.AngleClock

namespace VertexDecision.DiskSection.Alg.Data
open Flare

set_option maxHeartbeats 600000

variable {A B D E F : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E] [Fintype F]
variable [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E] [DecidableEq F]
def diskBound (r u n : ℕ) := bound (6789*r) (u+12084*r) (212*r) (212*r) (6789*r) n

theorem bound_mono {n f d e v l n' f' d' e' v' l' : ℕ} (a : n ≤ n') (b : f ≤ f')
    (c : d ≤ d') (g : e ≤ e') (x : v ≤ v') (y : l ≤ l') :
    bound n f d e v l ≤ bound n' f' d' e' v' l' := by
  unfold bound
  dsimp only
  unfold Printer.arithmeticBudget armBits Network.depthBudget Network.searchBudget
    Network.stepBudget
  gcongr

variable (a : Data A B D E F) (vs : List (A ⊕ B))

omit [DecidableEq F] in
theorem disk_work {uses : F → A ⊕ B → Prop} (p : a.Listed uses) (full : a.net.Complete) (fe : a.faces.Nodup)
    (ee : a.net.edges.Nodup)
    {r u : ℕ} (ds : Nat.card D ≤ 212*r) (es : Nat.card E ≤ Nat.card D)
    (fa : Nat.card (Tile F D) ≤ u + 12084*r) (va : Nat.card (Site A B D) ≤ 6789*r) :
    a.work (a.names vs).length ≤ diskBound r u a.bits := by
  have v : Fintype.card (A ⊕ B) ≤ Fintype.card (Site A B D) := by
    simp only [Site,Fintype.card_sum]; omega
  have f : Fintype.card F ≤ Fintype.card (Tile F D) := by
    simp only [Tile,Fintype.card_sum]; omega
  rw [Nat.card_eq_fintype_card] at ds fa va
  simp only [Nat.card_eq_fintype_card] at es
  refine (a.work_bound p full _).trans (bound_mono ?_ ?_ ?_ ?_ ?_ le_rfl)
  · exact (a.names_once vs).length_le_card.trans va
  · exact fe.length_le_card.trans (f.trans fa)
  · exact full.once.length_le_card.trans ds
  · exact ee.length_le_card.trans (es.trans ds)
  · exact v.trans va

end VertexDecision.DiskSection.Alg.Data
