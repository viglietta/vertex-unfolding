import VertexDecision.KeptTransfer
import VertexDecision.RimNoncrossing

noncomputable section
namespace VertexDecision.DiskSection
open Flare Cap Cap.Links DiskMap DiskArms
open Branches (Carries Kept Start initial points)

open scoped Classical
set_option maxHeartbeats 500000

variable {U D E : Type} {G : Links D E} {s : E} {M q t : ℝ} {rank : D → ℝ} {b : Batch D}
    {K : Subfield ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {r : Seats G}

theorem Seats.pair_eq {v : Development (b.faces walls)}
    (pins : ∀ u, v.place (.inl (Seats.exterior s u)) (r.point rim u) =
      v.place (.inr (G.port u,side (r.pick b u))) (r.point rim u))
    {d : D} {k : Fin 3} {f g : Shell.All U E D Panel} (j : r.pair s b d k f g) :
    v.place f (rim d k) = v.place g (rim d k) := by
  obtain ⟨u,rfl,rfl,h⟩ := j
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (pins u).symm
  exact pins u

namespace Kit
variable [Fintype U] [Fintype D] [Fintype E]
variable (k : Kit M q t K walls rim rank b r s)
local notation "St" => initial walls s

include k in
theorem grow_at_kept (count : Fintype.card E + 1 = Fintype.card D)
    (first : St (.inr false) (r.point rim (s,false)))
    (second : St (.inr true) (r.point rim (s,true))) {n : ℕ} {W : D → V3}
    (plan : k.stock.Schedule n W) (inj : Function.Injective (({b with W := W} : Batch D).faces walls))
    (d : Development St) (conn : d.connected)
    (support : Cell.Almost (points d) (d.place (.inr false) (r.point rim (s,false)))
      (d.place (.inr true) (r.point rim (s,true))) (tilt M))
    (diam : ∀ i x, St i x →
      sq2 (d.place i x-d.place (.inr true) (r.point rim (s,true))) ≤ (scale t/2)^2) :
    ∃ v : Development (({b with W := W} : Batch D).faces walls),
      v.connected ∧ Carries d v ∧
      (∀ u, v.place (.inl (Seats.exterior s u)) (r.point rim u) =
        v.place (.inr (G.port u,side (r.pick b u))) (r.point rim u)) ∧
      (∀ z i, v.place (.inr (z,side i)) (b.low z i) = v.place (.inr (z,cap i)) (b.low z i) ∧
        v.place (.inr (z,side i)) (b.high z i) = v.place (.inr (z,cap i)) (b.high z i)) ∧
      ∀ z i j, v.place (.inr (z,cap i)) (W z) = v.place (.inr (z,cap j)) (W z) := by
  have sockets : k.stock.SocketAt (r.point rim) := Batch.seat k.valid r
  obtain ⟨a,full,run⟩ := Branches.Stock.roots_kept sockets (k.entry false) (k.entry true)
    St (.inr false) (.inr true) plan
  obtain ⟨_,_,panel⟩ := (k.entry false).2
  obtain ⟨R,orient⟩ := Branches.orient_filler d conn first second support panel.positive diam
  obtain ⟨u,con,old,left,right,rings,ports⟩ := run _ orient
  have one : Function.Injective (k.stock.result walls W) := by rw [k.shape W]; exact inj
  have trans := full.transfer_kept count (w := walls) (fun _ _ => rfl) one u con
  rw [k.shape W] at trans
  obtain ⟨v,vc,pres⟩ := trans
  refine ⟨v,vc,((R.carries _ d).trans old).trans pres,?_,?_,?_⟩
  · rintro ⟨e,j⟩
    apply Kept.eq _ inj
    by_cases eq : e = s
    · subst e
      cases j
      · simp only [Seats.exterior,ite_true]; exact pres left
      · simp only [Seats.exterior,Prod.mk.injEq,Bool.true_eq_false,and_false,ite_false]; exact pres right
    simp only [Seats.exterior,Prod.mk.injEq,eq,false_and,ite_false]
    exact pres (ports e eq j)
  · intro z i
    constructor
    · apply Kept.eq _ inj
      exact pres ((rings z).edges i).1
    · apply Kept.eq _ inj
      exact pres ((rings z).edges i).2
  intro z i j
  apply Kept.eq _ inj
  exact pres ((rings z).tips i j)

end Kit
end VertexDecision.DiskSection
