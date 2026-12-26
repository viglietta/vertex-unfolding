import VertexDecision.Segments

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s : ℝ} {a b c d : Label} {x y : V2} {own : Bool}

theorem rear_chord (u : AtRear x) (v : AtRear y) : Short 3 x y := by
  obtain ⟨xl,xr⟩ := abs_le.mp u.1
  obtain ⟨yl,yr⟩ := abs_le.mp v.1
  obtain ⟨a,b⟩ := abs_le.mp u.2
  obtain ⟨c,d⟩ := abs_le.mp v.2
  have m := sq_le_sq' (by linarith : -(26/10) ≤ y.1-x.1) (by linarith : y.1-x.1 ≤ 26/10)
  have n := sq_le_sq' (by linarith : -(2/100) ≤ y.2-x.2) (by linarith : y.2-x.2 ≤ 2/100)
  simp only [Short,sq2,dot2,Prod.fst_sub,Prod.snd_sub]
  linarith

theorem stub (pos : 0 < s) (sm : s ≤ 1/10000) (a : Label) :
    Trail (Short 3) (rear s a).dropLast (short s) := by
  have h : Along (Short 3) (lead s a.owns) (rear s a).tail :=
    along_of_all (AtRear) (rear_support pos sm a (start s a)).1
      (fun _ m => (rear_support pos sm a (List.mem_of_mem_tail m)).1)
      (fun _ _ l r => rear_chord l r)
  cases a <;> exact h

theorem bevel_chord (s : ℝ) (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool) :
    Short (5/2) (short s) (turn (lead s own)) := by
  have rear : AtRear (lead s own) := by
    have t := (rear_support pos sm (attached own) (start s (attached own))).1
    rwa [show (attached own).owns = own by cases own <;> rfl] at t
  have x : (lead s own).1 = -5/4 := by cases own <;> rfl
  obtain ⟨l,r⟩ := abs_le.mp rear.2
  have m := sq_le_sq' (by linarith : -(8/5) ≤ 5/2-(lead s own).2-1)
    (by linarith : 5/2-(lead s own).2-1 ≤ 8/5)
  have n := sq_le_sq' (by linarith : -(13/10) ≤ (5:ℝ)/2-5/4-s)
    (by linarith : (5:ℝ)/2-5/4-s ≤ 13/10)
  simp only [Short,sq2,dot2,turn,short,Prod.fst_sub,Prod.snd_sub,x]
  linarith

theorem arc_walk (pos : 0 < s) (sm : s ≤ 1/10000) (first last : Bool)
    (size : Short (5/2) x y) :
    Trail (Short 3) (x :: (after s x y first ++ before s x y last)) y := by
  apply along_of_all (onArc s x y) ⟨0,⟨le_rfl,zero_le_one⟩,(bend_start _ _ _).symm⟩
  · intro z hz
    simp only [List.mem_append,List.mem_singleton] at hz
    rcases hz with h|rfl
    · obtain ⟨t,l,r,k⟩ := caps pos sm _ _ _ h
      exact ⟨t,⟨l,r⟩,k⟩
    exact ⟨1,⟨zero_le_one,le_rfl⟩,(bend_end _ _ _).symm⟩
  · intro u v a b
    unfold Short
    linarith [arc_size pos sm a b size]

private theorem piece_short (pos : 0 < s) (sm : s ≤ 1/10000) (a b : Label) :
    Trail (Short 3) (piece s a b) (turn (lead s b.owns)) := by
  have k := arc_walk pos sm a.bond b.owns (bevel_chord s pos sm b.owns)
  have eq : piece s a b = (rear s a).dropLast ++
      (short s :: (after s (short s) (turn (lead s b.owns)) a.bond ++
        before s (short s) (turn (lead s b.owns)) b.owns)) := by
    cases a <;> simp [piece,rear]
  rw [eq]
  exact (stub pos sm a).join rfl k

private theorem piece_head (s : ℝ) (a b : Label) :
    (piece s a b).head? = some (lead s a.owns) := by cases a <;> rfl

theorem ordinary_short (pos : 0 < s) (sm : s ≤ 1/10000) (a b c d : Label) :
    Trail (Short 3) (ordinary s a b c d) (lead s a.owns) := by
  have u := piece_short pos sm a b
  have v := (piece_short pos sm b c).map turn (fun _ _ h => h.turn)
  have w := (piece_short pos sm c d).map (turn ∘ turn) (fun _ _ h => h.turn.turn)
  have z := (piece_short pos sm d a).map (turn ∘ turn ∘ turn) (fun _ _ h => h.turn.turn.turn)
  change Trail (Short 3) _ (turn (turn (turn (turn (lead s a.owns))))) at z
  rw [fourth] at z
  exact ((u.join (by simp [piece_head]) v).join (by simp [piece_head]) w).join
    (by simp [piece_head]) z

private theorem tiny (pos : 0 < s) (sm : s ≤ 1/10000) :
    (tau s)^2 + (tau s*s + eta s)^2 < (12*delta s)^2 := by
  obtain ⟨h,_,_,_,k,m,_⟩ := grade_range pos sm
  have a : tau s = 5/2 * delta s := by unfold tau delta; ring
  have b : 0 < tau s := by rw [a]; positivity
  have p := mul_le_mul_of_nonneg_left sm b.le
  have e : (tau s*s + eta s)^2 ≤ (delta s)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [a] at e ⊢
  linarith [sq_pos_of_pos h]

theorem shoulder_short (pos : 0 < s) (sm : s ≤ 1/10000) :
    Short (12*delta s) (long s) (longBack s) ∧ Short (12*delta s) (shortBack s) (short s) := by
  simp only [Short,long,longBack,short,shortBack,sq2,dot2,Prod.fst_sub,Prod.snd_sub]
  constructor <;> linarith only [tiny pos sm]

theorem joint_short (pos : 0 < s) (sm : s ≤ 1/10000) (size : Short 11 x y) :
    Short (12*delta s) x (bend s x y (delta s)) ∧
      Short (12*delta s) (bend s x y (1-delta s)) y := by
  obtain ⟨h,k,_,_,_,_,_⟩ := grade_range pos sm
  have h1 := secant_length pos sm (t := 0) (u := delta s) (r := delta s)
    ⟨le_rfl,zero_le_one⟩ ⟨h.le,by linarith⟩ (by simp [abs_of_pos h]) size
  have h2 := secant_length pos sm (t := 1-delta s) (u := 1) (r := delta s)
    ⟨by linarith,by linarith⟩ ⟨zero_le_one,le_rfl⟩ (by simp [abs_of_pos h]) size
  rw [bend_start] at h1
  rw [bend_end] at h2
  unfold Short
  constructor <;> linarith [sq_pos_of_pos h]

end VertexDecision.Lock.Plate
