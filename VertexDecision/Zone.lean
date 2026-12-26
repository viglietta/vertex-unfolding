import VertexDecision.SquareTile

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {x y z w : V2} {s t r : ℝ} {f : Front} {own : Bool}

def Front.radius : Front → ℝ
  | .test _ _ | .tether => 7/4
  | .jaw _ _ => 5

def EndZone (r : ℝ) (z : V2) := |z.1| ≤ r ∧ 0 < z.2 ∧ z.2 ≤ 8
def Enclosed (r : ℝ) (z : V2) := |z.1| ≤ r+1/20 ∧ 0 < z.2 ∧ z.2 ≤ 8+1/20

theorem EndZone.enclosed (h : EndZone r z) : Enclosed r z :=
  ⟨by linarith [h.1],h.2.1,by linarith [h.2.2]⟩

theorem EndZone.box (h : EndZone r z) (sm : r ≤ 5) : Box z :=
  ⟨h.1.trans (by linarith),abs_le.mpr ⟨by linarith [h.2.1],by linarith [h.2.2]⟩⟩

theorem EndZone.bend (a : EndZone r x) (b : EndZone r y) (small : r ≤ 5)
    (margin : 1/40 ≤ x.2 ∨ 1/40 ≤ y.2) (pos : 0 < s) (sm : s ≤ 1/10000)
    (lo : 0 ≤ t) (hi : t ≤ 1) : Enclosed r (Plate.bend s x y t) := by
  obtain ⟨d,ds,_⟩ := grade_range pos sm
  have dsq : (delta s)^2 ≤ 1/10000 := by nlinarith
  have non : 0 ≤ 1-t := by linarith
  have u : 0 ≤ (delta s)^2*t*(1-t) := by positivity
  have k : (delta s)^2*t*(1-t) ≤ 1/10000 :=
    le_trans (mul_le_of_le_one_right (by positivity) (by linarith))
      (le_trans (mul_le_of_le_one_right (sq_nonneg _) hi) dsq)
  have bound (v : ℝ) (l : -10 ≤ v) (h : v ≤ 10) :
      -(1/20) ≤ (delta s)^2*t*(1-t)*v ∧ (delta s)^2*t*(1-t)*v ≤ 1/20 := by
    constructor <;> linarith only [k,mul_le_mul_of_nonneg_left l u,mul_le_mul_of_nonneg_left h u]
  have far : Far x ∨ Far y := margin.imp (fun p => ⟨a.box small,p⟩) (fun p => ⟨b.box small,p⟩)
  refine ⟨?_,bend_above pos sm (a.box small) (b.box small) far a.2.1 b.2.1 lo hi,?_⟩
  · obtain ⟨p,q⟩ := bound (y.2-x.2) (by linarith [a.2.2,b.2.1]) (by linarith [a.2.1,b.2.2])
    obtain ⟨ax,ay⟩ := abs_le.mp a.1
    obtain ⟨bx,by'⟩ := abs_le.mp b.1
    simp only [Plate.bend,perp,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,
      Prod.smul_fst,smul_eq_mul,abs_le]
    unfold delta at p q
    constructor <;> linarith only [p,q,mul_le_mul_of_nonneg_left ax non,
      mul_le_mul_of_nonneg_left ay non,mul_le_mul_of_nonneg_left bx lo,
      mul_le_mul_of_nonneg_left by' lo]
  · obtain ⟨p,q⟩ := bound (y.1-x.1)
      (by linarith [(abs_le.mp a.1).2,(abs_le.mp b.1).1])
      (by linarith [(abs_le.mp a.1).1,(abs_le.mp b.1).2])
    simp only [Plate.bend,perp,Prod.fst_sub,Prod.snd_sub,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    unfold delta at p
    linarith only [p,mul_le_mul_of_nonneg_left a.2.2 non,mul_le_mul_of_nonneg_left b.2.2 lo]

private theorem ranges (f : Front) : 7/4 ≤ f.radius ∧ f.radius ≤ 5 := by
  cases f <;> norm_num [Front.radius]

private theorem sides (pos : 0 < s) (sm : s ≤ 1/10000) (wide : 7/4 ≤ r) :
    (EndZone r (L s) ∧ 1/40 ≤ (L s).2) ∧ (EndZone r (R s) ∧ 1/40 ≤ (R s).2) := by
  obtain ⟨l,k⟩ := chain_dir pos sm
  simp only [EndZone,L,R,leftEnd,rightEnd,abs_le]
  repeat' apply And.intro
  all_goals linarith

private theorem center (pos : 0 < s) (sm : s ≤ 1/10000)
    (small : r ≤ 5) (a : EndZone r x ∧ 1/40 ≤ x.2) (b : EndZone r y ∧ 1/40 ≤ y.2)
    (two : Bool) (pt : z ∈ middle s x y two) : Enclosed r z := by
  cases two <;> simp [middle] at pt
  · rcases pt with rfl|rfl <;> apply a.1.bend b.1 small (.inl a.2) pos sm <;> norm_num
  · rw [pt]
    exact a.1.bend b.1 small (.inl a.2) pos sm (by norm_num) (by norm_num)

private theorem point (pos : 0 < s) (sm : s ≤ 1/10000)
    (small : r ≤ 5) (a : EndZone r x ∧ 1/40 ≤ x.2) (b : EndZone r y ∧ 1/40 ≤ y.2)
    (c : EndZone r w ∧ 1/40 ≤ w.2)
    (tag : Bool) (pt : z ∈ tip s x y w tag) : Enclosed r z := by
  simp only [tip,List.mem_append,List.mem_singleton] at pt
  rcases pt with (((rfl|h)|rfl)|h)|rfl
  · exact a.1.enclosed
  · obtain ⟨t,lo,hi,rfl⟩ := caps pos sm false tag z (.inr h)
    exact a.1.bend b.1 small (.inl a.2) pos sm lo hi
  · exact b.1.enclosed
  · obtain ⟨t,lo,hi,rfl⟩ := caps pos sm tag false z (.inl h)
    exact b.1.bend c.1 small (.inl b.2) pos sm lo hi
  · exact c.1.enclosed

private theorem pointed (pos : 0 < s) (sm : s ≤ 1/10000)
    (wide : 7/4 ≤ r) (small : r ≤ 5)
    (a : EndZone r x ∧ 1/40 ≤ x.2) (b : EndZone r y ∧ 1/40 ≤ y.2) (c : EndZone r w ∧ 1/40 ≤ w.2)
    (i j k : Bool)
    (pt : z ∈ middle s (R s) x i ++ tip s x y w j ++ middle s w (L s) k) : Enclosed r z := by
  obtain ⟨l,r⟩ := sides pos sm wide
  simp only [List.mem_append] at pt
  rcases pt with (u|v)|w'
  · exact center pos sm small r a i u
  · exact point pos sm small a b c j v
  · exact center pos sm small c l k w'

private theorem front_inside (pos : 0 < s) (sm : s ≤ 1/10000) (ok : f.admissible)
    (pt : z ∈ front s f) : Enclosed f.radius z := by
  cases f with
  | test h m =>
    obtain ⟨l,r⟩ := sides pos sm (show (7:ℝ)/4 ≤ 7/4 by norm_num)
    have a : |h| ≤ 1/10 ∧ |m| ≤ 1 := ok
    obtain ⟨hl,hr⟩ := abs_le.mp a.1
    obtain ⟨ml,mr⟩ := abs_le.mp a.2
    have ends (w : ℝ) (left : -(1/4) ≤ w) (right : w ≤ 1/4) (t : ℝ)
        (lo : -(1/10) ≤ t) (hi : t ≤ 1/10) :
        EndZone (7/4) (w,5/2*(3+h+t)) ∧ 1/40 ≤ (5/2*(3+h+t)) := by
      simp only [EndZone,abs_le]
      repeat' apply And.intro
      all_goals linarith
    have u := ends (1/4) (by norm_num) le_rfl (m/10) (by linarith) (by linarith)
    have v := ends (-1/4) (by norm_num) (by norm_num) (-(m/10)) (by linarith) (by linarith)
    rw [← sub_eq_add_neg] at v
    simp only [front,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at pt
    rcases pt with (e|(rfl|rfl))|w
    · exact center pos sm (by norm_num : (7:ℝ)/4 ≤ 5) r u false e
    · exact u.1.enclosed
    · exact v.1.enclosed
    · exact center pos sm (by norm_num : (7:ℝ)/4 ≤ 5) v l false w
  | tether =>
    have k : s^2 ≤ s := by nlinarith
    simp only [front] at pt
    apply pointed (r := 7/4) pos sm le_rfl (by norm_num) _ _ _ _ _ _ pt
    all_goals
      simp only [EndZone,abs_le]
      repeat' apply And.intro
      all_goals linarith [sq_nonneg s]
  | jaw up forward =>
    cases up <;> cases forward <;> simp only [front,Front.radius] at pt ⊢ <;>
      apply pointed pos sm (by norm_num) le_rfl _ _ _ _ _ _ pt <;> norm_num [EndZone,abs_le]

theorem station_zone (pos : 0 < s) (sm : s ≤ 1/10000) (ok : f.admissible)
    (pt : z ∈ corners (station s own f)) : z = 0 ∨ Enclosed f.radius z := by
  obtain ⟨wide,tiny⟩ := ranges f
  obtain ⟨l,r⟩ := sides pos sm wide
  have base (x : V2) (pt : x ∈ rear s (attached own)) (nz : x ≠ 0) : EndZone f.radius x := by
    have low := (rear_inner pos sm pt).resolve_right (fun h => nz h.1)
    have box := (rear_support pos sm _ pt).1
    exact ⟨box.1.trans (by linarith),low,(abs_le.mp box.2).2.trans (by norm_num)⟩
  have left : lead s own ∈ rear s (attached own) := by cases own <;> simp [lead,attached,rear]
  have first := base _ left (by cases own <;> norm_num [lead,long,untagged])
  have last := base _ (finish s (attached own)) (by norm_num [short])
  simp only [corners,Set.mem_ofPred_eq,station,List.mem_append,List.mem_singleton] at pt
  rcases pt with ((((rfl|h)|h)|h)|rfl)|h
  · exact .inr l.1.enclosed
  · obtain ⟨t,lo,hi,rfl⟩ := caps pos sm false own z (.inr h)
    exact .inr (l.1.bend first tiny (.inl l.2) pos sm lo hi)
  · exact or_iff_not_imp_left.mpr (fun nz => (base _ h nz).enclosed)
  · obtain ⟨t,lo,hi,rfl⟩ := caps pos sm true false z (.inl h)
    exact .inr (last.bend r.1 tiny (.inr r.2) pos sm lo hi)
  · exact .inr r.1.enclosed
  · exact .inr (front_inside pos sm ok h)

end VertexDecision.Lock.Plate
