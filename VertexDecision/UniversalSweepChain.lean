import VertexDecision.UniversalSweepRow

noncomputable section
namespace VertexDecision.Universal.Stock.RowAxis
open Flare Tilt Ten Fabric
open Lock.Plate (Trail Perimeter)
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

variable {L : ℚ} {m : ℕ}

theorem edge8 {f : Fin 8 → V2} {u : V2} (h : ∀ i, order u (f i) (f (i+1))) :
    Trail (order u) (reverseList f) (f 7) :=
  ⟨(h 6).flip,(h 5).flip,(h 4).flip,(h 3).flip,(h 2).flip,(h 1).flip,
   (h 0).flip,(h 7).flip,trivial⟩

theorem edge9 {f : Fin 9 → V2} {u : V2} (h : ∀ i, order u (f i) (f (i+1))) :
    Trail (order u) (reverseList f) (f 8) :=
  ⟨(h 7).flip,(h 6).flip,(h 5).flip,(h 4).flip,(h 3).flip,(h 2).flip,(h 1).flip,
   (h 0).flip,(h 8).flip,trivial⟩

def axis (L : ℚ) (m : ℕ) (j : Bool) (i : Fin (m+3)) :=
  Narrow.axis (if i.val = m+2 then 8/5*World.key L j
    else if i.val = m+1 then -(7/5000) else 1/50)

theorem exactPts (L : ℚ) (m : ℕ) (j : Bool) (i : Fin (m+3)) :
    ∀ x ∈ Lock.Plate.corners (rim L m (.inr (j,i))), rational2 x := by
  intro x h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
  exact ⟨⟨q.1,rfl⟩,⟨q.2,rfl⟩⟩

theorem row (big : 40000 ≤ L) (j : Bool) (i : Fin (m+3)) :
    Good L (rim L m (.inr (j,i))) (real2 (attachment L j m i.val)) (axis L m j i) := by
  have hf := exactPts L m j i
  have cw := rich big m (.inr (j,i))
  have t := (pattern big m j).1
  have q : ScalarQ (World.key L j) := ⟨_,slope_real L j⟩
  rw [rim,vertices,polygon,ite_eq_right (ne_of_lt i.isLt)] at hf cw ⊢
  unfold attachment axis
  by_cases ne : i.val = m+2
  · have eq := ne
    rw [eq,ite_eq_left rfl,List.map_map] at hf cw
    have e : real2 ∘ shifted Shape.Vdata (slope L j) = Shape.V (World.key L j) :=
      funext (shifted_real _ L j)
    rw [ite_eq_left eq,List.map_map,e,ite_eq_left eq,ite_eq_left eq]
    rw [e] at hf cw
    have h := Shape.V_projection t.pos t.cap
    rw [show real2 (3,-2*slope L j) = Shape.V (World.key L j) 3 by
      norm_num [real2,slope_real,Shape.V,Shape.point,Shape.Vdata]; ring]
    exact fits big _ 3 7 _ (by unfold Narrow.axis; scalar_closure) h.1 cw rfl hf
      (Shape.V_wide t.cap (fun k => ⟨k,rfl⟩)) (fun k => (h.2.2 k).1)
      (edge8 (fun k => (h.2.2 k).2))
  rw [ite_eq_right ne] at hf cw
  rw [ite_eq_right ne,ite_eq_right ne,ite_eq_right ne]
  by_cases eq : i.val = m+1
  · rw [ite_eq_left eq,List.map_map] at hf cw
    have e : real2 ∘ shifted Shape.Udata (slope L j) = Shape.U (World.key L j) :=
      funext (shifted_real _ L j)
    rw [ite_eq_left eq,List.map_map,e,ite_eq_left eq,ite_eq_left eq]
    rw [e] at hf cw
    have h := Shape.U_projection t.pos t.cap
    rw [show real2 (18749/6250,1/100) = Shape.U (World.key L j) 3 by
      norm_num [real2,Shape.U,Shape.point,Shape.Udata]]
    exact fits big _ 3 8 _ (by unfold Narrow.axis; scalar_closure) h.1 cw rfl hf
      (Shape.U_wide (fun k => ⟨k,rfl⟩)) (fun k => (h.2.2 k).1)
      (edge9 (fun k => (h.2.2 k).2))
  have ne' := eq
  rw [ite_eq_right ne',List.map_map] at hf cw
  have e : real2 ∘ lead = Narrow.vertex (1/50) := funext lead_real
  rw [ite_eq_right ne',List.map_map,e,ite_eq_right ne',ite_eq_right ne']
  rw [e] at hf cw
  have h := Narrow.projection (r:=1/50) (by norm_num) le_rfl
  rw [show real2 (3,3/500) = Narrow.vertex (1/50) 3 by
    norm_num [real2,Narrow.vertex,Narrow.model,Narrow.changeY]]
  exact fits big _ 3 7 _ (by unfold Narrow.axis; scalar_closure) (Narrow.axis_length _) cw rfl hf
    (Narrow.wide (fun k => ⟨k,rfl⟩)) (fun k => (h k).1)
    (edge8 (fun k => (h k).2))

end VertexDecision.Universal.Stock.RowAxis
