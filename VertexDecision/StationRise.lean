import VertexDecision.Strict

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

def ray : V2 := (1,4/5)
def L (s : ℝ) := leftEnd s .station
def R (s : ℝ) := rightEnd s .station
def Broad (d : V2) := |d.1| ≤ 10 ∧ |d.2| ≤ 10
def Points (n d : V2) := Broad d ∧ 1/100 ≤ dot2 n d

variable {s h k ε : ℝ} {n a b d x y z : V2} {xs ys : List V2} {own : Bool}

private theorem slightly (small : Tol k) (box : Broad d) :
    |(shiftDir d k).1-d.1| ≤ 1/10^10 ∧ |(shiftDir d k).2-d.2| ≤ 1/10^10 := by
  have a := mul_le_mul small box.1 (abs_nonneg _) (by norm_num)
  have b := mul_le_mul small box.2 (abs_nonneg _) (by norm_num)
  norm_num [shiftDir,perp] at a b ⊢
  exact ⟨by linarith,by linarith⟩

theorem Points.up (h : Points n d) (nn : n = ray ∨ n = -ray) : Up n d := by
  intro i hi
  obtain ⟨p,q⟩ := slightly hi h.1
  have z := h.2
  rcases nn with rfl|rfl <;>
    simp only [ray,dot2,Prod.fst_neg,Prod.snd_neg] at z ⊢ <;>
    linarith [(abs_le.mp p).1,(abs_le.mp p).2,(abs_le.mp q).1,(abs_le.mp q).2]

theorem good_angle (x0 : Broad x) (y0 : Broad y)
    (ph : |h| ≤ ε) (pk : |k| ≤ ε) (le : ε ≤ 1/10) (p : 1000*ε < det x y) :
    0 < det (shiftDir x h) (shiftDir y k) := by
  have e : det (shiftDir x h) (shiftDir y k) =
      (1+h*k)*det x y+(h-k)*dot2 x y := by simp [shiftDir,perp,det,dot2]; ring
  have m : |dot2 x y| ≤ 200 := by
    unfold dot2
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul x0.1 y0.1 (abs_nonneg _) (by norm_num),
      mul_le_mul x0.2 y0.2 (abs_nonneg _) (by norm_num)]
  have pos : 0 ≤ ε := (abs_nonneg _).trans ph
  have g : |h*k| ≤ 1/100 := by
    rw [abs_mul]
    nlinarith [mul_le_mul ph pk (abs_nonneg _) pos]
  have f : |h-k| ≤ 2*ε := by linarith [abs_sub h k]
  have b := mul_le_mul f m (abs_nonneg _) (by positivity)
  rw [←abs_mul] at b
  have z := mul_le_mul_of_nonneg_right (abs_le.mp g).1 (by linarith : 0 ≤ det x y)
  rw [e]
  linarith [(abs_le.mp b).1]

theorem joins (x0 : Broad x) (y0 : Broad y) (ph : Tol h) (pk : Tol k)
    (p : 1/100 ≤ det x y) : 0 < det (shiftDir x h) (shiftDir y k) :=
  good_angle x0 y0 ph pk (by norm_num) (by linarith)

theorem chain_dir (pos : 0 < s) (sm : s ≤ 1/10000) :
    1/5 < slope s ∧ slope s < 21/100 := by
  have den : 0 < 157601-31920*s := by linarith
  exact ⟨(lt_div_iff₀ den).mpr (by linarith),(div_lt_iff₀ den).mpr (by linarith)⟩

private theorem ends (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool) :
    Points ray (lead s own-L s) ∧ Points ray (R s-short s) ∧
      (∀ a h, FlatDir a → Tol h → 0 < det (shiftDir (lead s own-L s) h) a) ∧
      (∀ a h, FlatDir a → Tol h → 0 < det a (shiftDir (R s-short s) h)) := by
  obtain ⟨p,q⟩ := chain_dir pos sm
  obtain ⟨_,k,_,_,h,e,_⟩ := grade_range pos sm
  have left : (lead s own-L s).1 = 1/2 ∧
      -11/100 ≤ (lead s own-L s).2 ∧ (lead s own-L s).2 ≤ -9/100 := by
    cases own <;> simp only [L,leftEnd,lead,long,untagged,Prod.fst_sub,Prod.snd_sub,ite_true,
      Bool.false_eq_true,ite_false] <;> exact ⟨by norm_num,by linarith,by linarith⟩
  have right : (R s-short s).1 = 3/4 ∧
      14/100 ≤ (R s-short s).2 ∧ (R s-short s).2 ≤ 16/100 := by
    simp only [R,rightEnd,short,Prod.fst_sub,Prod.snd_sub]
    exact ⟨by norm_num,by linarith,by linarith⟩
  have a : Points ray (lead s own-L s) := by
    simp only [Points,ray,dot2,Broad,abs_le]
    repeat' apply And.intro
    all_goals linarith
  have b : Points ray (R s-short s) := by
    simp only [Points,ray,dot2,Broad,abs_le]
    repeat' apply And.intro
    all_goals linarith
  refine ⟨a,b,?_,?_⟩
  · rintro v i ⟨pv,bv⟩ hi
    obtain ⟨m,n⟩ := slightly hi a.1
    simp only [abs_le] at m n bv
    let x := shiftDir (lead s own-L s) i
    have l : 0 < x.1 := by dsimp [x]; linarith
    have r : x.1 ≤ 1 := by dsimp [x]; linarith
    have t : x.2 ≤ -1/20 := by dsimp [x]; linarith
    change 0 < det x v
    unfold det
    linarith only [pv,mul_le_mul_of_nonneg_left bv.1 l.le,
      mul_le_mul_of_nonneg_right r pv.le,mul_le_mul_of_nonneg_right t pv.le]
  · rintro v i ⟨pv,bv⟩ hi
    obtain ⟨m,n⟩ := slightly hi b.1
    simp only [abs_le] at m n bv
    let x := shiftDir (R s-short s) i
    have l : 0 < x.1 := by dsimp [x]; linarith
    have r : x.1 ≤ 1 := by dsimp [x]; linarith
    have t : 1/20 ≤ x.2 := by dsimp [x]; linarith
    change 0 < det v x
    unfold det
    linarith only [pv,mul_le_mul_of_nonneg_left bv.2 l.le,
      mul_le_mul_of_nonneg_right r pv.le,mul_le_mul_of_nonneg_right t pv.le]

def stationRear (s : ℝ) (own : Bool) := before s (L s) (lead s own) own ++
    rear s (attached own) ++ after s (short s) (R s) true

theorem rising_rear (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool) :
    ∃ a h, Tol h ∧ Chain ray a (shiftDir (R s-short s) h) (L s) (R s) (stationRear s own) := by
  obtain ⟨i,j,x,y⟩ := ends pos sm own
  obtain ⟨a,b,pa,pb,mid⟩ := rear_chain (r := 4/5) pos sm (by norm_num) (attached own)
  rw [show (attached own).owns = own by cases own <;> rfl] at mid
  obtain ⟨c,d,_,pd,left⟩ := (i.up (.inl rfl)).arc pos sm false own
  obtain ⟨e,f,pe,pf,right⟩ := (j.up (.inl rfl)).arc pos sm true false
  have k := (left.join mid (x _ _ pa pd)).join right (y _ _ pb pe)
  refine ⟨shiftDir (lead s own-L s) c,f,pf,?_⟩
  cases own <;> simpa [stationRear,before,after,rear,attached,lead,List.append_assoc] using k

theorem rising_lateral (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool)
    (p : Points ray (x-R s)) (cross : 1/100 ≤ det (R s-short s) (x-R s))
    (r : Rises ray (R s) x xs) :
    ∃ a h, Tol h ∧ Chain ray a (shiftDir (x-R s) h) (L s) x (stationRear s own ++ R s :: xs) := by
  obtain ⟨a,b,hb,left⟩ := rising_rear pos sm own
  obtain ⟨c,d,hc,hd,right⟩ := r
  exact ⟨_,d,hd,left.join right (joins (ends pos sm own).2.1.1 p.1 hb hc cross)⟩

end VertexDecision.Lock.Plate
