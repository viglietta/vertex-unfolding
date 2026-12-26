import VertexDecision.KeptKit

noncomputable section
namespace VertexDecision.DiskSection

open Flare Cap Cap.Links DiskMap DiskArms
open Branches (Carries Kept Start initial points)
open scoped Classical
set_option maxHeartbeats 450000

variable {U D E : Type} {G : Links D E} {s : E} {M q t : ℝ} {rank : D → ℝ} {b : Batch D}
    {K : Subfield ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {r : Seats G}

def startFace (s : E) : Start U → Shell.All U E D Panel
  | .inl u => Shell.plate u
  | .inr false => .inl Shell.firstWall
  | .inr true => .inl (Shell.filler s)

theorem startFace_eq (b : Batch D) (walls : Shell.Core U E → V3 → Prop) (s : E) (i : Start U) :
    b.faces walls (startFace s i) = initial walls s i := by
  rcases i with i|(_|_) <;> rfl

structure Retains (r : Seats G) (s : E) (b : Batch D)
    (walls : Shell.Core U E → V3 → Prop) (rim : D → Fin 3 → V3)
    (d : Development (initial walls s)) (v : Development (b.faces walls)) : Prop where
  connected : v.connected
  carries : Carries d v
  old : ∀ i j p, initial walls s i p → initial walls s j p →
    d.place i p = d.place j p → v.place (startFace s i) p = v.place (startFace s j) p
  pairs : ∀ z k f g, r.pair s b z k f g → v.place f (rim z k) = v.place g (rim z k)
  edges : ∀ z i, v.place (.inr (z,side i)) (b.low z i) = v.place (.inr (z,cap i)) (b.low z i) ∧
    v.place (.inr (z,side i)) (b.high z i) = v.place (.inr (z,cap i)) (b.high z i)
  tips : ∀ z i j, v.place (.inr (z,cap i)) (b.W z) = v.place (.inr (z,cap j)) (b.W z)

namespace Kit
variable [Fintype U] [Fintype D] [Fintype E]
variable (k : Kit M q t K walls rim rank b r s)

local notation "St" => initial walls s

include k in
theorem grow_ranked (count : Fintype.card E + 1 = Fintype.card D)
    (first : St (.inr false) (r.point rim (s,false)))
    (second : St (.inr true) (r.point rim (s,true))) {n : ℕ}
    (plan : k.stock.Schedule n b.W) (inj : Function.Injective (b.faces walls))
    (ρ : Seats.Reading U E D) (cut : Seats.CutRanks b ρ)
    (d : Development St) (conn : d.connected)
    (support : Cell.Almost (points d) (d.place (.inr false) (r.point rim (s,false)))
      (d.place (.inr true) (r.point rim (s,true))) (tilt M))
    (diam : ∀ i x, St i x →
      sq2 (d.place i x-d.place (.inr true) (r.point rim (s,true))) ≤ (scale t/2)^2) :
    ∃ (a : Seats G) (v : Development (b.faces walls)),
      a.atRim = r.atRim ∧ a.point rim = r.point rim ∧
      a.Nonalternating s b ρ ∧ Retains a s b walls rim d v := by
  let ord := r.priority s ρ
  let a := r.reversePlan ord
  have alt : a.Nonalternating s b ρ := Seats.no_alternation cut (r.reverse_nested ord)
  obtain ⟨v,vc,keep,pins,links,tips⟩ := (k.reordered ord).grow_at_kept count first second
    ((k.reorder_schedule ord _ _).mpr plan) inj d conn support diam
  refine ⟨a,v,rfl,rfl,alt,vc,keep,?_,?_,links,tips⟩
  · intro i j p hi hj eq
    apply Kept.eq _ inj
    rw [startFace_eq,startFace_eq]
    exact keep ⟨i,j,rfl,rfl,hi,hj,eq⟩
  exact fun _ _ _ _ e => Seats.pair_eq (v:=v) (rim:=rim) pins e

end Kit
end VertexDecision.DiskSection
