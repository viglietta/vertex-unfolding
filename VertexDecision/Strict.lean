import VertexDecision.Rounding

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s h r : ℝ} {x y : V2} {a b c d : Label}

def Slant (v : V2) := 7/5 ≤ v.1 ∧ v.1 ≤ 8/5 ∧ 6/5 ≤ v.2 ∧ v.2 ≤ 13/10

private theorem slanted (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool) (hh : Tol h) :
    Slant (shiftDir (turn (lead s own)-short s) h) := by
  obtain ⟨l,lim,_,_,k,m,_⟩ := grade_range pos sm
  obtain ⟨a,b⟩ := abs_le.mp hh
  have u := mul_le_mul_of_nonneg_right a pos.le
  have v := mul_le_mul_of_nonneg_right b pos.le
  have w := mul_le_mul_of_nonneg_right a k.le
  have t := mul_le_mul_of_nonneg_right b k.le
  cases own <;>
    simp only [Slant,shiftDir,turn,perp,lead,short,long,untagged,Bool.false_eq_true,
      ite_false,ite_true,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  all_goals
    repeat' apply And.intro
    all_goals linarith

private theorem enter (u : FlatDir x) (v : Slant y) : 0 < det x y := by
  have a := mul_le_mul_of_nonneg_left v.2.2.1 u.1.le
  have b := mul_le_mul_of_nonneg_right (abs_le.mp u.2).2 (show 0 ≤ y.1 by linarith [v.1])
  have c := mul_le_mul_of_nonneg_left v.2.1 u.1.le
  unfold det
  linarith [u.1]

private theorem exit (v : Slant y) (u : FlatDir x) : 0 < det y (perp x) := by
  have a := mul_le_mul_of_nonneg_left v.1 u.1.le
  have b := mul_le_mul_of_nonneg_right (abs_le.mp u.2).1 (show 0 ≤ y.2 by linarith [v.2.2.1])
  have c := mul_le_mul_of_nonneg_left v.2.2.2 u.1.le
  simp only [det,perp]
  linarith [u.1]

def inner (s : ℝ) (a b : Label) :=
  (rear s a).tail.dropLast ++ short s ::
    (after s (short s) (turn (lead s b.owns)) a.bond ++ before s (short s) (turn (lead s b.owns)) b.owns)

theorem piece_eq (s : ℝ) (a b : Label) : piece s a b = lead s a.owns :: inner s a b := by
  cases a <;> simp [piece,lead,rear,inner,Label.owns]

private theorem piece_rise (pos : 0 < s) (sm : s ≤ 1/10000) (hr : |r| ≤ 1) (a b : Label) :
    ∃ x y, FlatDir x ∧ Slant y ∧
      Chain (1,r) x y (lead s a.owns) (turn (lead s b.owns)) (inner s a b) := by
  obtain ⟨i,j,hi,hj,left⟩ := rear_chain pos sm hr a
  have up : Up (1,r) (turn (lead s b.owns)-short s) := by
    intro k hk
    obtain ⟨l,u,p,q⟩ := slanted pos sm b.owns hk
    have ab := (abs_le.mp hr).1
    simp only [dot2]
    nlinarith
  obtain ⟨u,v,hu,hv,right⟩ := up.arc pos sm a.bond b.owns
  exact ⟨_,_,hi,slanted pos sm _ hv,left.join right (enter hj (slanted pos sm _ hu))⟩

def half (s : ℝ) (a b c : Label) :=
  inner s a b ++ turn (lead s b.owns) :: (inner s b c).map turn

private theorem half_rise (pos : 0 < s) (sm : s ≤ 1/10000) (a b c : Label) :
    ∃ x y, Chain (1,1) x y (lead s a.owns) (turn (turn (lead s c.owns))) (half s a b c) := by
  obtain ⟨u,v,_,endV,l⟩ := piece_rise (r := 1) pos sm (by norm_num) a b
  obtain ⟨w,z,startW,_,r⟩ := piece_rise (r := -1) pos sm (by norm_num) b c
  have t := r.turn
  rw [show perp (1,-1) = (1,1) by simp [perp]] at t
  exact ⟨_,_,l.join t (exit endV startW)⟩

theorem ordinary_strict (pos : 0 < s) (sm : s ≤ 1/10000) (a b c d : Label) :
    Trail (StrictSide (corners (ordinary s a b c d))) (ordinary s a b c d) (lead s a.owns) := by
  obtain ⟨u,v,l⟩ := half_rise pos sm a b c
  obtain ⟨w,z,t⟩ := half_rise pos sm c d a
  have k := t.turn.turn
  rw [show perp (perp (1,1)) = -(1,1) by simp [perp],fourth] at k
  have eq : ordinary s a b c d =
      lead s a.owns :: (half s a b c ++ turn (turn (lead s c.owns)) ::
        ((half s c d a).map turn).map turn) := by
    simp only [ordinary,piece_eq,half,List.map_cons,List.map_append,List.map_map,
      List.append_assoc,List.cons_append,Function.comp_apply]
  rw [eq]
  exact l.close k

end VertexDecision.Lock.Plate
