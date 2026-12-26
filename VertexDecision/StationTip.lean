import VertexDecision.NearSides

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate

variable {s : ℝ} {f : Front} {o : Bool} {a b c : V2}

def Crown (s : ℝ) (A : Set V2) (p : V2) :=
  Tight s A p ∧ ∀ z ∈ A, z ≠ p → z.2 < p.2

private theorem peak (h : Tiny s) (o : Bool) (ok : f.admissible)
    (pre post : List V2) (eq : front s f = pre ++ tip s a b c true ++ post)
    (ab : Short 11 a b) (bc : Short 11 b c) (x : a.1-b.1 ≤ 5) (y : b.1-c.1 ≤ 5)
    (u : s ≤ b.2-a.2) (v : s ≤ b.2-c.2) :
    Crown s (Lock.Plate.corners (station s o f)) b := by
  let l := bend s a b (1-delta s)
  let r := bend s b c (delta s)
  have t : Adjacent (Lock.Plate.corners (station s o f)) l b r := by
    apply Adjacent.of_list (station_strict h.1 h.sm o ok)
      ([L s] ++ stationRear s o ++ [R s] ++ pre ++ [a]) (c::post)
    simp only [l,r,station,eq,stationRear,tip,before,after,ite_true,L,R,delta,
      List.append_assoc,List.cons_append,List.nil_append]
  refine ⟨⟨l,r,t,(joint_short h.1 h.sm ab).2,(joint_short h.1 h.sm bc).1⟩,?_⟩
  have d := h.tolerance.1
  have small := h.tolerance.2.1
  have p := (grade_range h.1 h.sm).2.1
  have k : 0 < (delta s)^2*(1-delta s) :=
    mul_pos (sq_pos_of_pos d) (by linarith)
  have bound : (delta s)^2*(1-delta s)*5 < s := by
    nlinarith [sq_nonneg (delta s),mul_pos d (sq_pos_of_pos d)]
  have left : l.2 < b.2 := by
    have e : b.2-l.2 = delta s*(b.2-a.2-(delta s)^2*(1-delta s)*(a.1-b.1)) := by
      simp [l,bend,perp,delta]; ring
    rw [← sub_pos,e]
    exact mul_pos d (by linarith [mul_le_mul_of_nonneg_left x k.le])
  have right : r.2 < b.2 := by
    have e : b.2-r.2 = delta s*(b.2-c.2-(delta s)^2*(1-delta s)*(b.1-c.1)) := by
      simp [r,bend,perp,delta]; ring
    rw [← sub_pos,e]
    exact mul_pos d (by linarith [mul_le_mul_of_nonneg_left y k.le])
  exact fun _ g i => t.high left right g i

theorem station_crown (h : Tiny s) (o : Bool) (ok : f.admissible)
    (g : (Descriptor.station o f).tip = true) :
    Crown s (Lock.Plate.corners (station s o f)) ((Descriptor.station o f).apex s) := by
  cases f with
  | test => contradiction
  | tether =>
    let y := 5/2*(3-s^2)
    let a : V2 := (5/4,y-5*s/4)
    let c : V2 := (-5/4,y-5*s/4)
    apply peak (a := a) (c := c) h o ok (Lock.Plate.middle s (R s) a false) (Lock.Plate.middle s c (L s) false) rfl
    all_goals
      norm_num [Short,sq2,dot2,Descriptor.apex,a,c,y]
      <;> nlinarith [h.sm,h.1,mul_le_mul_of_nonneg_right h.sm h.1.le]
  | jaw u v =>
    cases u <;> cases v <;> try contradiction
    let a : V2 := (5,5)
    let c : V2 := (-(5/2),5/2*(3-1/10^7))
    apply peak (a := a) (c := c) h o ok (Lock.Plate.middle s (R s) a true) (Lock.Plate.middle s c (L s) false) rfl
    all_goals norm_num [Short,sq2,dot2,Descriptor.apex,a,c] <;> linarith [h.2]

end VertexDecision.Trace.Build
