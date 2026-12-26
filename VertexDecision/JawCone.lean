import VertexDecision.BarRead

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s r y e : ℝ} {q z p : V2} {u f : Bool}

def ratio (u : Bool) : ℝ := if u then 5/3 else 1/100000000

def Flanks (u : Bool) (r y : ℝ) := 0 ≤ r ∧ ratio u*y ≤ r ∧ -(2/5)*y ≤ r

private theorem chamber (lo : 0 ≤ e) (hi : e ≤ 1/1000000000)
    (b : 0 ≤ (2+e)*r + (1-2*e)*y)
    (a : 0 ≤ (crown u+neck u*e)*r - (neck u-crown u*e)*y) :
    Flanks u r y := by
  have c : 0 < crown u+neck u*e := by cases u <;> norm_num [neck,crown] <;> linarith
  have d : (crown u+neck u*e)*ratio u ≤ neck u-crown u*e := by
    cases u <;> norm_num [neck,crown,ratio] <;> linarith
  have j : 0 < 2+e := by linarith
  have k : (2+e)*(2/5) ≤ 1-2*e := by linarith
  have i : 0 < ratio u := by cases u <;> norm_num [ratio]
  rcases le_total 0 y with h|h
  · have x : ratio u*y ≤ r := by
      apply le_of_mul_le_mul_left _ c
      linarith only [a,mul_le_mul_of_nonneg_right d h]
    have t := (mul_nonneg i.le h).trans x
    exact ⟨t,x,by linarith⟩
  · have x : -(2/5)*y ≤ r := by
      apply le_of_mul_le_mul_left _ j
      linarith only [b,mul_le_mul_of_nonpos_right k h]
    have t : 0 ≤ r := by linarith
    exact ⟨t,(mul_nonpos_of_nonneg_of_nonpos i.le h).trans t,x⟩

private theorem simple_sides {a b c : V2} {i j : Bool}
    (frontlist : front s (.jaw u f) =
      middle s (R s) a i ++ [a,b,c] ++ middle s c (L s) j)
    (pos : 0 < s) (sm : s ≤ 1/10000) (pt : q ∈ corners (station s true (.jaw u f))) :
    0 ≤ det (b-a) (q-a) ∧ 0 ≤ det (c-b) (q-b) := by
  let xs := [L s] ++ stationRear s true ++ [R s] ++ middle s (R s) a i
  let ys := middle s c (L s) j
  let A := corners (station s true (.jaw u f))
  have h : Trail (StrictSide A) (xs ++ a::b::c::ys) (L s) := by
    have proof := station_strict (f := .jaw u f) pos sm true trivial
    simpa only [xs,ys,A,station,stationRear,frontlist,R,L,List.append_assoc,List.cons_append,
      List.nil_append] using proof
  have eq : Trail (StrictSide A) ((xs ++ [a]) ++ b::c::ys) (L s) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
  exact ⟨(h.pair xs _).weak pt,(eq.pair (xs ++ [a]) _).weak pt⟩

private theorem rounded_sides (pos : 0 < s) (sm : s ≤ 1/10000)
    (pt : q ∈ corners (station s true (.jaw false true))) :
    let a : V2 := (5,5)
    let b : V2 := (0,15/2)
    let c : V2 := (-(5/2),5/2*(3-1/10^7))
    let l := bend s a b (1-delta s)
    let r := bend s b c (delta s)
    0 ≤ det (b-l) (q-l) ∧ 0 ≤ det (r-b) (q-b) := by
  intro a b c l r
  let xs := [L s] ++ stationRear s true ++ [R s] ++ middle s (R s) a true ++ [a]
  let ys := [c] ++ middle s c (L s) false
  let A := corners (station s true (.jaw false true))
  have h : Trail (StrictSide A) (xs ++ l::b::r::ys) (L s) := by
    have proof := station_strict (f := .jaw false true) pos sm true trivial
    simpa only [xs,ys,A,l,r,a,b,c,station,stationRear,front,tip,before,after,
      Bool.false_eq_true,Bool.not_true,Bool.not_false,Bool.or_false,Bool.and_true,ite_false,ite_true,delta,R,L,List.append_assoc,List.cons_append,
      List.nil_append] using proof
  have eq : Trail (StrictSide A) ((xs ++ [l]) ++ b::r::ys) (L s) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
  exact ⟨(h.pair xs _).weak pt,(eq.pair (xs ++ [l]) _).weak pt⟩

private theorem shaped (pos : 0 < s) (sm : s ≤ 1/10000)
    (pt : q ∈ corners (station s true (.jaw u f))) :
    Flanks u (3-2*q.2/5) (hand f*2*q.1/5) := by
  cases u <;> cases f
  · obtain ⟨a,b⟩ := simple_sides (u := false) (f := false)
      (a := (5/2,5/2*(3-1/10^7))) (b := (0,15/2)) (c := (-5,5))
      (i := false) (j := true) rfl pos sm pt
    apply chamber (e := 0) le_rfl (by norm_num)
    all_goals simp [det,crown,neck,hand] at *; linarith
  · obtain ⟨a,b⟩ := rounded_sides pos sm pt
    obtain ⟨lo,hi,_⟩ := grade_range pos sm
    have tiny : delta s^2 ≤ 1/1000000000 := by nlinarith
    have k : 0 < 1-delta s := by linarith
    apply chamber (e := delta s^2*(1-delta s)) (by positivity)
      ((mul_le_of_le_one_right (sq_nonneg _) (by linarith)).trans tiny)
    all_goals
      apply nonneg_of_mul_nonneg_left _ lo
      simp only [det,bend,perp,delta,hand,neck,crown,ite_true,Bool.false_eq_true,ite_false,
        Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at a b ⊢
    · linear_combination 4/25 * a
    · linear_combination 4/25 * b
  · obtain ⟨a,b⟩ := simple_sides (u := true) (f := false)
      (a := (5/4,5)) (b := (0,15/2)) (c := (-5,5))
      (i := true) (j := true) rfl pos sm pt
    apply chamber (e := 0) le_rfl (by norm_num)
    all_goals simp [det,crown,neck,hand] at *; linarith
  · obtain ⟨a,b⟩ := simple_sides (u := true) (f := true)
      (a := (5,5)) (b := (0,15/2)) (c := (-(5/4),5))
      (i := true) (j := true) rfl pos sm pt
    apply chamber (e := 0) le_rfl (by norm_num)
    all_goals simp [det,crown,neck,hand] at *; linarith

theorem jaw_limits (pos : 0 < s) (sm : s ≤ 1/10000) (pt : z ∈ jaw s p u f) :
    Flanks u (hand f*(z.1-p.1)) (z.2-p.2) ∧ hand f*(z.1-p.1) ≤ 3 ∧ |z.2-p.2| ≤ 21/10 := by
  obtain ⟨x,hx,rfl⟩ := pt
  have a := shaped pos sm hx
  have z := station_zone (f := .jaw u f) pos sm trivial hx
  have q : 0 ≤ x.2 ∧ |x.1| ≤ 5+1/20 := by
    rcases z with rfl|⟨h,j,k⟩
    · norm_num
    · exact ⟨j.le,h⟩
  have first : hand f*((jawPose p f x).1-p.1) = 3-2*x.2/5 := by
    cases f <;> simp [jawPose,stand,world,place,hand,E,N]
  have second : (jawPose p f x).2-p.2 = hand f*2*x.1/5 := by
    cases f <;> simp [jawPose,stand,world,place,hand,E,N]; ring
  rw [first,second]
  refine ⟨a,by linarith [q.1],?_⟩
  obtain ⟨i,j⟩ := abs_le.mp q.2
  cases f <;> simp only [hand,ite_true,Bool.false_eq_true,ite_false,abs_le] <;>
    constructor <;> linarith

end VertexDecision.Lock.Plate
