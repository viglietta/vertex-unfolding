import VertexDecision.StationRise

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s t h m : ℝ} {a b c p q r : V2} {xs ys : List V2}

def RightTip (p : V2) := 1/4 ≤ p.1 ∧ p.1 ≤ 5 ∧ 5 ≤ p.2 ∧ p.2 ≤ 8
def LeftTip (p : V2) := -5 ≤ p.1 ∧ p.1 ≤ -1/4 ∧ 5 ≤ p.2 ∧ p.2 ≤ 8

theorem lateral (pos : 0 < s) (sm : s ≤ 1/10000) (ok : RightTip p) :
    Points ray (p-R s) ∧ 1/100 ≤ det (R s-short s) (p-R s) := by
  obtain ⟨x,y,u,v⟩ := ok
  obtain ⟨l,r⟩ := chain_dir pos sm
  simp only [Points,Broad,abs_le,ray,short,R,rightEnd,det,dot2,Prod.fst_sub,Prod.snd_sub]
  have j := mul_le_mul_of_nonneg_right r.le (by linarith : 0 ≤ p.1)
  repeat' apply And.intro
  all_goals linarith

theorem returning (pos : 0 < s) (sm : s ≤ 1/10000) (ok : LeftTip p) :
    Points (-ray) (L s-p) := by
  obtain ⟨x,y,u,v⟩ := ok
  obtain ⟨l,r⟩ := chain_dir pos sm
  simp only [Points,Broad,abs_le,ray,L,leftEnd,dot2,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg]
  repeat' apply And.intro
  all_goals linarith

def SoundFront (s : ℝ) (own : Bool) (xs : List V2) :=
  let w := L s :: (stationRear s own ++ R s :: xs)
  Trail (StrictSide (corners w)) w (L s)

theorem close_front (own : Bool)
    (up : Chain ray a b (L s) p (stationRear s own ++ R s :: xs))
    (dn : Chain (-ray) c r p (L s) ys) : SoundFront s own (xs ++ p :: ys) := by
  have h := up.close dn
  simp only [List.append_assoc,List.cons_append] at h
  exact h

private theorem test_rise (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool)
    (a : RightTip p) (b : LeftTip q) (d : Points (-ray) (q-p))
    (turn : 1/100 ≤ det (q-p) (L s-q)) :
    SoundFront s own (middle s (R s) p false ++ [p,q] ++ middle s q (L s) false) := by
  obtain ⟨u,v⟩ := lateral pos sm a
  have w := returning pos sm b
  obtain ⟨x,h,_,path⟩ := rising_lateral pos sm own u v ((u.up (.inl rfl)).divided pos sm false)
  obtain ⟨k,l,hk,_,right⟩ := (w.up (.inr rfl)).divided pos sm false
  have zero : Tol 0 := by norm_num [Tol]
  have left : Chain (-ray) (shiftDir (q-p) 0) (shiftDir (q-p) 0) p q [] := by
    simpa [shiftDir] using single (n := -ray) (x := p) (y := q) (by linarith [d.2])
  have down := left.join right (joins d.1 w.1 zero hk turn)
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using close_front own path down

theorem test_strict (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool)
    (ok : (Front.test h m).admissible) : SoundFront s own (front s (.test h m)) := by
  have bounds : |h| ≤ 1/10 ∧ |m| ≤ 1 := ok
  obtain ⟨hl,hr⟩ := abs_le.mp bounds.1
  obtain ⟨ml,mr⟩ := abs_le.mp bounds.2
  obtain ⟨l,r⟩ := chain_dir pos sm
  simp only [front]
  apply test_rise pos sm
  all_goals
    simp only [RightTip,LeftTip,Points,Broad,abs_le,ray,L,leftEnd,det,dot2,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg]
    repeat' apply And.intro
    all_goals linarith

theorem jaw_rise (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool)
    (i j k : Bool) (a : RightTip p) (b : LeftTip r)
    (d : Points (-ray) (q-p)) (e : Points (-ray) (r-q))
    (t : 1/100 ≤ det (q-p) (r-q)) (f : 1/100 ≤ det (r-q) (L s-r)) :
    SoundFront s own (middle s (R s) p i ++ tip s p q r j ++ middle s r (L s) k) := by
  obtain ⟨u,v⟩ := lateral pos sm a
  have w := returning pos sm b
  obtain ⟨x,h,_,path⟩ := rising_lateral pos sm own u v ((u.up (.inl rfl)).divided pos sm i)
  obtain ⟨_,l,_,hl,left⟩ := (d.up (.inr rfl)).arc pos sm false j
  obtain ⟨m,n,hm,hn,mid⟩ := (e.up (.inr rfl)).arc pos sm j false
  obtain ⟨z,_,hz,_,right⟩ := (w.up (.inr rfl)).divided pos sm k
  have down := (left.join mid (joins d.1 e.1 hl hm t)).join right (joins e.1 w.1 hn hz f)
  simpa [tip,before,after,List.append_assoc] using close_front own path down

theorem reverse_jaw_rise (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool)
    (a : RightTip p) (b : LeftTip r)
    (d : Points ray (q-p)) (e : Points (-ray) (r-q))
    (t : 1/100 ≤ det (p-R s) (q-p)) (f : 1/100 ≤ det (r-q) (L s-r)) :
    SoundFront s own (middle s (R s) p true ++ tip s p q r false ++ middle s r (L s) true) := by
  obtain ⟨u,v⟩ := lateral pos sm a
  have w := returning pos sm b
  obtain ⟨x,h,hh,path⟩ := rising_lateral pos sm own u v ((u.up (.inl rfl)).divided pos sm true)
  obtain ⟨l,_,hl,_,left⟩ := (d.up (.inl rfl)).straight
  obtain ⟨_,n,_,hn,mid⟩ := (e.up (.inr rfl)).straight
  obtain ⟨z,_,hz,_,right⟩ := (w.up (.inr rfl)).divided pos sm true
  have up := path.join left (joins u.1 d.1 hh hl t)
  have down := mid.join right (joins e.1 w.1 hn hz f)
  have h := up.close down
  simpa [SoundFront,Trail,Around,tip,before,after,List.append_assoc] using h

set_option maxHeartbeats 1000000 in
theorem jaw_strict (pos : 0 < s) (sm : s ≤ 1/10000) (own u v : Bool) :
    SoundFront s own (front s (.jaw u v)) := by
  obtain ⟨l,r⟩ := chain_dir pos sm
  cases u <;> cases v <;> simp only [front,Bool.false_eq_true,ite_false,ite_true,
    Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.or_true,Bool.or_false]
  · apply jaw_rise pos sm <;>
      norm_num [RightTip,LeftTip,Points,Broad,abs_le,ray,L,leftEnd,det,dot2]
    linarith
  · apply jaw_rise pos sm <;>
      norm_num [RightTip,LeftTip,Points,Broad,abs_le,ray,L,leftEnd,det,dot2]
    linarith
  · apply reverse_jaw_rise pos sm <;>
      norm_num [RightTip,LeftTip,Points,Broad,abs_le,ray,L,leftEnd,R,rightEnd,det,dot2] <;> linarith
  · apply jaw_rise pos sm <;>
      norm_num [RightTip,LeftTip,Points,Broad,abs_le,ray,L,leftEnd,det,dot2]
    linarith

end VertexDecision.Lock.Plate
