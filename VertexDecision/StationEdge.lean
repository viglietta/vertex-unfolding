import VertexDecision.Projection

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s : ℝ} {own swap : Bool} {p q r : V2} {f : Front}

def Front.orientation (swap : Bool) : Front → Prop
  | .test _ _ => True
  | .tether => True
  | .jaw _ _ => swap = true

private theorem range (pos : 0 < s) (sm : s ≤ 1/10000) :
    1/5 < slope s ∧ slope s < 21/100 := by
  have den : 0 < 157601-31920*s := by linarith
  exact ⟨(lt_div_iff₀ den).mpr (by linarith),(div_lt_iff₀ den).mpr (by linarith)⟩

private theorem left_rear (pos : 0 < s) (sm : s ≤ 1/10000) (own swap : Bool) :
    Room swap 1 (leftEnd s .station) (lead s own) := by
  obtain ⟨l,r⟩ := range pos sm
  obtain ⟨_,t,_,_,k,e,_⟩ := grade_range pos sm
  cases own <;> cases swap <;>
    simp only [Room,leftEnd,lead,long,untagged,coord,Prod.fst_sub,Prod.snd_sub,
      ite_true,Bool.false_eq_true,ite_false,abs_le]
  all_goals
    repeat' apply And.intro
    all_goals linarith

private theorem right_rear (pos : 0 < s) (sm : s ≤ 1/10000) (swap : Bool) :
    Room swap 1 (short s) (rightEnd s .station) := by
  obtain ⟨l,r⟩ := range pos sm
  cases swap <;>
    simp only [Room,rightEnd,short,coord,Prod.fst_sub,Prod.snd_sub,
      ite_true,Bool.false_eq_true,ite_false,abs_le]
  all_goals
    repeat' apply And.intro
    all_goals linarith

private theorem rear_path (pos : 0 < s) (sm : s ≤ 1/10000) (own swap : Bool) :
    Trail (Projected swap) ([leftEnd s .station] ++ before s (leftEnd s .station) (lead s own) own ++
      rear s (attached own) ++ after s (short s) (rightEnd s .station) true) (rightEnd s .station) := by
  have l := (left_rear pos sm own swap).walk pos sm false own
  have r := (right_rear pos sm swap).walk pos sm true false
  have w := (stub pos sm (attached own)).weaken (fun _ _ h => h.projected swap)
  have head : (rear s (attached own)).dropLast.head? = some (lead s own) := by cases own <;> rfl
  have k := (l.join head w).join rfl r
  cases own <;> simpa only [before,after,Bool.false_eq_true,ite_false,ite_true,List.nil_append,
    List.append_nil,attached,rear,List.dropLast_cons_cons,List.dropLast_singleton,List.cons_append] using k

private theorem pointed (pos : 0 < s) (sm : s ≤ 1/10000)
    (x : Room swap 1 p q) (y : Room swap 1 q r) (tag : Bool) :
    Trail (Projected swap) ([p] ++ before s p q tag ++ [q] ++ after s q r tag) r := by
  have l := x.walk pos sm false tag
  have k := l.join rfl (y.walk pos sm tag false)
  simpa [before,after,List.append_assoc] using k

private theorem jaw (pos : 0 < s) (sm : s ≤ 1/10000) (i j k : Bool)
    (u : Room swap (if i then 2 else 3) (rightEnd s .station) p)
    (v : Room swap 1 p q) (w : Room swap 1 q r)
    (z : Room swap (if k then 2 else 3) r (leftEnd s .station)) :
    Trail (Projected swap) (rightEnd s .station ::
      (middle s (rightEnd s .station) p i ++ tip s p q r j ++ middle s r (leftEnd s .station) k))
      (leftEnd s .station) := by
  have a := (Room.middle i u pos sm).join rfl (pointed pos sm v w j)
  have b := a.join rfl (Room.middle k z pos sm)
  simpa only [tip,List.append_assoc,List.cons_append,List.nil_append] using b

private theorem test (pos : 0 < s) (sm : s ≤ 1/10000)
    (u : Room swap 3 (rightEnd s .station) p)
    (v : Room swap 1 p q) (z : Room swap 3 q (leftEnd s .station)) :
    Trail (Projected swap) (rightEnd s .station ::
      (middle s (rightEnd s .station) p false ++ [p,q] ++ middle s q (leftEnd s .station) false))
      (leftEnd s .station) := by
  have a : Trail (Projected swap) [p] q := v.walk pos sm false false
  have b := ((Room.middle false u pos sm).join rfl a).join rfl (Room.middle false z pos sm)
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using b

set_option maxHeartbeats 1500000 in
private theorem front_path (pos : 0 < s) (sm : s ≤ 1/10000) (ok : f.admissible)
    (dir : f.orientation swap) :
    Trail (Projected swap) (rightEnd s .station :: front s f) (leftEnd s .station) := by
  obtain ⟨l,r⟩ := range pos sm
  cases f with
  | test h m =>
    have ranges : |h| ≤ 1/10 ∧ |m| ≤ 1 := ok
    obtain ⟨h1,h2⟩ := abs_le.mp ranges.1
    obtain ⟨m1,m2⟩ := abs_le.mp ranges.2
    simp only [front]
    apply test pos sm
    all_goals
      cases swap <;> simp only [Room,coord,Bool.false_eq_true,ite_true,ite_false,leftEnd,
        rightEnd,Prod.fst_sub,Prod.snd_sub,abs_le]
      all_goals
        repeat' apply And.intro
        all_goals linarith
  | tether =>
    have sq := sq_nonneg s
    have h : s^2 ≤ s := by nlinarith
    simp only [front]
    apply jaw pos sm
    all_goals
      cases swap <;> simp only [Room,coord,Bool.false_eq_true,ite_true,ite_false,leftEnd,
        rightEnd,Prod.fst_sub,Prod.snd_sub,abs_le]
      all_goals
        repeat' apply And.intro
        all_goals linarith
  | jaw u v =>
    have e : swap = true := dir
    rw [e]
    cases u <;> cases v <;> simp only [front] <;> apply jaw pos sm
    all_goals
      norm_num [Room,coord,abs_le,rightEnd,leftEnd]
      repeat' apply And.intro
      all_goals linarith

theorem station_projected (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool)
    (ok : f.admissible) (dir : f.orientation swap) :
    Trail (Projected swap) (station s own f) (leftEnd s .station) := by
  have h := (rear_path pos sm own swap).join rfl (front_path pos sm ok dir)
  simpa only [station,List.append_assoc,List.cons_append,List.nil_append] using h

end VertexDecision.Lock.Plate
