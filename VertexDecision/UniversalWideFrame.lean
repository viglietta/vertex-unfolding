import VertexDecision.UniversalWideProfiles

noncomputable section
namespace VertexDecision.Universal.Fabric.Wide
open Flare Trace Build Ten Ten.World Tilt
open VertexDecision.Universal.Lattice (read unit)
open Decor (Weld Rims Sound main anchor)
open VertexDecision.Array (Equation)
open Printer (PrintOrder)
open Wire (Sheet route)
open scoped Classical
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {sense : Sheet u h Q → Bool} (big : 40000 ≤ L)
    (s : TileTime.Stations L sense)

open Travel (Broad Profile)
open Regular (cell)
variable {v : Distance.Block Q}

open Relation Travel
open VertexDecision.Universal.Lattice (Parts LeadsOf)
open Wire (Frame)
variable (g : Profiles s)

theorem used_cell (v : Distance.Block Q) (x : XY)
    (k : (cell h v,x) ∈ Exclusive.slots (route u h Q).board.pins) :
    (menu big s g).accepts (cell h v) x := by
  obtain ⟨i,t⟩ := (Prong.flexible big sense v).enters _ k
  have w : (block (sense:=sense) big v).can (Prong.mark u v x) :=
    ⟨_,(Prong.flexible big sense v).fit i,t⟩
  have e : ¬ Decor.active (cell h v) = true := Bool.eq_false_iff.mp (Regular.passive h v)
  change (item big s g (cell h v)).can (origin big s (cell h v) x)
  erw [item,dite_eq_right e,adjust_can,origin,part,sheet,dite_eq_right e]
  cases v <;> exact w

theorem broad_cell {i : Sheet u h Q} {x : XY}
    (a : Regular.paired (cell h v) i x) (b : Decor.active i = true) :
    Broad (item big s g (cell h v)) (origin big s (cell h v) x) := by
  have w : Broad (block (sense:=sense) big v) (Prong.mark u v x) :=
    ⟨by change (6:ℝ)/25 ≤ 1; norm_num, ((Prong.flexible big sense v).passes i x a b).1.le⟩
  have e : ¬ Decor.active (cell h v) = true := Bool.eq_false_iff.mp (Regular.passive h v)
  erw [Broad,item,dite_eq_right e,adjust_width,adjust_limit,origin,part,sheet,dite_eq_right e]
  cases v <;> exact w

theorem enters {i : Frame u h Q} {x : XY}
    (k : (Sum.inl i,x) ∈ Exclusive.slots (route u h Q).board.pins) :
    (menu big s g).accepts (.inl i) x := by
  by_cases e : Decor.connector i = true
  · exact (occupied big s g (i:=.inl i) e x k).2
  rcases i with (z|l)|⟨a,_|_⟩|j
  · exact used_cell big s g (.inl z) x k
  · exact (e rfl).elim
  · exact (e rfl).elim
  · exact used_cell big s g (.inr a) x k
  exact (e rfl).elim

def charge (g : Profiles s) (q : Pin (Sheet u h Q)) :=
  Travel.Projection (route u h Q).board (menu big s g).xs (menu big s g).old (menu big s g).item q

theorem edge_charge {q : Pin (Frame u h Q)} (k : q ∈ (Wire.frame u h Q).pins) :
    charge big s g (q.map Sum.inl) := by
  have i := (route u h Q).old.pins q k
  obtain ⟨v,e,b,_,t⟩ := Regular.classify k
  have a : Decor.active (Regular.edge e) = true := Regular.active e
  cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false] at t <;> subst q
  · have z : Regular.paired (cell h v) (Regular.edge e) (Distance.Rail.tip e false) := .inl i
    have p := occupied big s g a _ (Exclusive.slot_iff.mpr ⟨_,i,.inr rfl⟩)
    exact (broad_cell big s g z a).join p.1
  have z : Regular.paired (cell h v) (Regular.edge e) (Distance.Rail.tip e true) := .inr i
  have p := occupied big s g a _ (Exclusive.slot_iff.mpr ⟨_,i,.inl rfl⟩)
  exact p.1.join (broad_cell big s g z a)

end VertexDecision.Universal.Fabric.Wide
