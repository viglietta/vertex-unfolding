import VertexDecision.RecordBudget
import VertexDecision.WriteTable

namespace VertexDecision.DiskSection.Alg.Data
open DiskMap

variable {A B D E F : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq F]
variable (a : Data A B D E F) (vs : List (A ⊕ B))

def staging (v f d : ℕ) :=
  (v + indices.length*d + 1)^2 + (f + panels.length*d + 1)^2

def serializeCharge :=
  let n := (a.names vs).length
  staging vs.length a.faces.length a.net.nodes.length + n +
    charge a.tiles (fun f => 1+(a.outputRow f).length*(n+3))

def writeBudget (r u : ℕ) :=
  let n := 6789*r
  let f := u + 12084*r
  staging (947*r) f (212*r) + n + f*(1+(n+4)*(n+3))

theorem writeBudget_mono {r u r' u' : ℕ} (h : r ≤ r') (g : u ≤ u') :
    writeBudget r u ≤ writeBudget r' u' := by
  dsimp only [writeBudget,staging]
  gcongr

variable [Fintype A] [Fintype B] [Fintype D] [Fintype F]

theorem serialize_bound {uses : F → A ⊕ B → Prop} (p : a.Listed uses) (full : a.net.Complete)
    (fe : a.faces.Nodup) {r u : ℕ} (ds : Nat.card D ≤ 212*r)
    (fa : Nat.card (Tile F D) ≤ u + 12084*r) (va : Nat.card (Site A B D) ≤ 6789*r)
    (raw : vs.length ≤ 947*r) : a.serializeCharge vs ≤ writeBudget r u := by
  have v : Fintype.card (A ⊕ B) ≤ Fintype.card (Site A B D) := by
    simp only [Site,Fintype.card_sum]; omega
  have f : Fintype.card F ≤ Fintype.card (Tile F D) := by
    simp only [Tile,Fintype.card_sum]; omega
  rw [Nat.card_eq_fintype_card] at ds fa va
  have nn := (a.names_once vs).length_le_card.trans va
  have tt := a.tiles_once.length_le_card.trans fa
  have ff := fe.length_le_card.trans (f.trans fa)
  have dd := full.once.length_le_card.trans ds
  have row (g : Tile F D) : (a.outputRow g).length ≤ 6789*r+4 := by
    rcases g with g|⟨d,k⟩
    · rw [outputRow,List.length_map]
      exact ((p.once g).length_le_card.trans (v.trans va)).trans (Nat.le_add_right _ _)
    · rw [outputRow,List.length_map]
      exact (DiskMap.simple k).2.2.trans (Nat.le_add_left _ _)
  dsimp only [serializeCharge,writeBudget,staging]
  apply Nat.add_le_add
  · gcongr
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ tt)
  apply charge_le
  intro x _
  gcongr
  exact row x

end VertexDecision.DiskSection.Alg.Data
