import VertexDecision.OrientedMountRoots

noncomputable section
namespace VertexDecision.Branches.Stock
open Flare Cap Cap.Links DiskSection

variable {U D E F : Type} {m : Stock D E} {w : D → V3} {z : D}
    {rev : D → Index → Bool} {shape : F → V3 → Prop} {d : Development shape}

theorem directed_result (m : Stock D E) (rev : D → Index → Bool)
    (walls : Shell.Core U E → V3 → Prop) (W : D → V3) :
    (m.directed rev).result walls W = m.result walls W := by
  funext f
  rcases f with f|⟨a,_|_,i⟩
  · rfl
  · rfl
  exact m.directed_crown rev a i (W a)

theorem Around.undirect (h : (m.directed rev).Around w d z) : m.Around w d z := by
  constructor
  · intro i
    have u := h.edges i
    rw [directed_crown] at u
    change Kept d (m.side z i) (m.crown z i (w z)) (lead (rev z i) (m.A z i) (m.C z i)) ∧
           Kept d (m.side z i) (m.crown z i (w z)) (trail (rev z i) (m.A z i) (m.C z i)) at u
    cases e : rev z i
    · rw [e] at u
      exact u
    · rw [e] at u
      exact u.symm
  intro i j
  have a := h.tips i j
  rwa [directed_crown,directed_crown] at a

end VertexDecision.Branches.Stock

namespace VertexDecision.DiskSection
open Flare Cap Cap.Links DiskMap DiskArms
open Branches (Carries Kept Start initial points FaceRule Follows)

open scoped Classical
set_option maxHeartbeats 500000

variable {U D E : Type} {G : Links D E} {s : E} {M q t : ℝ} {rank : D → ℝ} {b : Batch D}
    {K : Subfield ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {r : Seats G}

variable {T : FaceRule}

namespace Kit
variable [Fintype U] [Fintype D] [Fintype E]
variable (k : Kit M q t K walls rim rank b r s)
local notation "St" => initial walls s

include k in
theorem grow_at_oriented (count : Fintype.card E + 1 = Fintype.card D)
    (first : St (.inr false) (r.point rim (s,false)))
    (second : St (.inr true) (r.point rim (s,true))) {n : ℕ} {W : D → V3}
    (plan : k.stock.Schedule n W) (inj : Function.Injective (({b with W := W} : Batch D).faces walls))
    (rev : D → Index → Bool) (rule : (k.stock.directed rev).FitsRule W T)
    (d : Development St) (conn : d.connected) (ok : Follows T d)
    (support : Cell.Almost (points d) (d.place (.inr false) (r.point rim (s,false)))
      (d.place (.inr true) (r.point rim (s,true))) (tilt M))
    (diam : ∀ i x, St i x →
      sq2 (d.place i x-d.place (.inr true) (r.point rim (s,true))) ≤ (scale t/2)^2) :
    ∃ v : Development (({b with W := W} : Batch D).faces walls),
      v.connected ∧ Carries d v ∧ Follows T v ∧
      (∀ u, v.place (.inl (Seats.exterior s u)) (r.point rim u) =
        v.place (.inr (G.port u,side (r.pick b u))) (r.point rim u)) ∧
      (∀ z i, v.place (.inr (z,side i)) (b.low z i) = v.place (.inr (z,cap i)) (b.low z i) ∧
        v.place (.inr (z,side i)) (b.high z i) = v.place (.inr (z,cap i)) (b.high z i)) ∧
      ∀ z i j, v.place (.inr (z,cap i)) (W z) = v.place (.inr (z,cap j)) (W z) := by
  have sockets : k.stock.SocketAt (r.point rim) := Batch.seat k.valid r
  obtain ⟨a,full,run⟩ := Branches.Stock.roots_oriented (sockets.directed rev)
    ((k.entry false).directed rev) ((k.entry true).directed rev)
    St (.inr false) (.inr true) (plan.directed rev) rule
  obtain ⟨_,_,panel⟩ := (k.entry false).2
  obtain ⟨R,orient⟩ := Branches.orient_filler d conn first second support panel.positive diam
  obtain ⟨u,con,old,retained,left,right,rings,ports⟩ := run _ orient
  have final := (k.stock.directed_result rev walls W).trans (k.shape W)
  have one : Function.Injective ((k.stock.directed rev).result walls W) := by rw [final]; exact inj
  have trans := full.transfer_oriented count (w := walls) (fun _ _ => rfl) one u con
    (retained (ok.rotate R _))
  rw [final] at trans
  obtain ⟨v,vc,pres,valid⟩ := trans
  refine ⟨v,vc,((R.carries _ d).trans old).trans pres,valid,?_,?_,?_⟩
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
      exact pres ((rings z).undirect.edges i).1
    · apply Kept.eq _ inj
      exact pres ((rings z).undirect.edges i).2
  intro z i j
  apply Kept.eq _ inj
  exact pres ((rings z).undirect.tips i j)

include k in
theorem grow_ranked_oriented (count : Fintype.card E + 1 = Fintype.card D)
    (first : St (.inr false) (r.point rim (s,false)))
    (second : St (.inr true) (r.point rim (s,true))) {n : ℕ}
    (plan : k.stock.Schedule n b.W) (inj : Function.Injective (b.faces walls))
    (ρ : Seats.Reading U E D) (cut : Seats.CutRanks b ρ)
    (rev : D → Index → Bool) (rule : (k.stock.directed rev).FitsRule b.W T)
    (d : Development St) (conn : d.connected) (ok : Follows T d)
    (support : Cell.Almost (points d) (d.place (.inr false) (r.point rim (s,false)))
      (d.place (.inr true) (r.point rim (s,true))) (tilt M))
    (diam : ∀ i x, St i x →
      sq2 (d.place i x-d.place (.inr true) (r.point rim (s,true))) ≤ (scale t/2)^2) :
    ∃ (a : Seats G) (v : Development (b.faces walls)),
      a.atRim = r.atRim ∧ a.point rim = r.point rim ∧
      a.Nonalternating s b ρ ∧ Follows T v ∧ Retains a s b walls rim d v := by
  let ord := r.priority s ρ
  let a := r.reversePlan ord
  have alt : a.Nonalternating s b ρ := Seats.no_alternation cut (r.reverse_nested ord)
  have perm : ((k.reordered ord).stock.directed rev).FitsRule b.W T :=
    ⟨rule.sides,rule.caps,rule.walls⟩
  obtain ⟨v,vc,keep,valid,pins,links,tips⟩ := (k.reordered ord).grow_at_oriented count first second
    ((k.reorder_schedule ord _ _).mpr plan) inj rev perm d conn ok support diam
  refine ⟨a,v,rfl,rfl,alt,valid,vc,keep,?_,?_,links,tips⟩
  · intro i j p hi hj eq
    apply Kept.eq _ inj
    rw [startFace_eq,startFace_eq]
    exact keep ⟨i,j,rfl,rfl,hi,hj,eq⟩
  exact fun _ _ _ _ e => Seats.pair_eq (v:=v) (rim:=rim) pins e

end Kit
end VertexDecision.DiskSection
