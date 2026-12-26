import VertexDecision.Key

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare
open VertexDecision.Slide (Near)

variable {x y z q p : V2} {s t : ℝ} {a b c d : Label}

def AllowedMid (a : Label) := a.bond = true ∨ a.tip = true

def InnerSide (a : Label) (x : V2) := 0 < x.2 ∨ x = 0 ∧ AllowedMid a

def Inside (a b c d : Label) (x : V2) :=
  InnerSide a x ∧ InnerSide b (turn (turn (turn x))) ∧
    InnerSide c (turn (turn x)) ∧ InnerSide d (turn x)

theorem InnerSide.height (pt : InnerSide a x) : 0 ≤ x.2 := by
  rcases pt with e|⟨rfl,_⟩
  · exact e.le
  · simp

theorem rear_inner (pos : 0 < s) (sm : s ≤ 1/10000)
    (pt : x ∈ rear s a) : InnerSide a x := by
  obtain ⟨l,r,_,_,e,hi,_⟩ := grade_range pos sm
  have m : tau s ≤ 1/100 := by unfold tau; nlinarith
  have sel : x = 0 ∧ AllowedMid a ∨ x = untagged s ∨ x = short s ∨
      x = long s ∨ x = shortBack s ∨ x = longBack s := by
    cases a <;> simp [rear,AllowedMid,Label.tip,Label.bond] at pt ⊢ <;> tauto
  rcases sel with h|rfl|rfl|rfl|rfl|rfl
  · exact .inr h
  all_goals
    apply Or.inl
    simp only [untagged,short,long,shortBack,longBack]
    linarith [mul_le_mul_of_nonneg_right m pos.le]

theorem bend_above (pos : 0 < s) (sm : s ≤ 1/10000)
    (bx : Box x) (by' : Box y) (far : Far x ∨ Far y)
    (px : 0 < x.2) (py : 0 < y.2) (lo : 0 ≤ t) (hi : t ≤ 1) :
    0 < (bend s x y t).2 := by
  obtain ⟨d,ds,_⟩ := grade_range pos sm
  have dsq : (delta s)^2 ≤ 1/10000 := by nlinarith
  have top : y.1-x.1 ≤ 12 := by linarith [(abs_le.mp bx.1).1,(abs_le.mp by'.1).2]
  have bound : (delta s)^2 * (y.1-x.1) ≤ 1/100 := by
    linarith [mul_le_mul_of_nonneg_left top (sq_nonneg (delta s))]
  have non : 0 ≤ 1-t := by linarith
  have lim := mul_le_mul_of_nonneg_right bound (mul_nonneg lo non)
  have eq : (bend s x y t).2 = (1-t)*x.2 + t*y.2 -
      ((delta s)^2 * (y.1-x.1))*t*(1-t) := by simp [bend,delta,perp]; ring
  rw [eq]
  rcases far with h|h
  · have g := mul_le_mul_of_nonneg_left h.2 non
    rcases eq_or_lt_of_le hi with rfl|lt
    · simpa using py
    linarith only [g,lim,mul_nonneg lo py.le,sq_nonneg (1-t),lt]
  · have g := mul_le_mul_of_nonneg_left h.2 lo
    rcases eq_or_lt_of_le lo with rfl|lt
    · simpa using px
    linarith only [g,lim,mul_nonneg non px.le,sq_nonneg t,lt]

theorem far_corners (pt : AtRear x) :
    Far (turn x) ∧ Far (turn (turn x)) ∧ Far (turn (turn (turn x))) := by
  obtain ⟨l,r⟩ := abs_le.mp pt.1
  obtain ⟨a,b⟩ := abs_le.mp pt.2
  simp only [Far,Box,abs_le,turn]
  repeat' apply And.intro
  all_goals linarith

theorem Far.above (h : Far x) : 0 < x.2 := by linarith [h.2]

private theorem piece_inside (pos : 0 < s) (sm : s ≤ 1/10000)
    (pt : z ∈ piece s a b) : Inside a b c d z := by
  simp only [piece,List.mem_append,or_assoc] at pt
  rcases pt with h|h
  · obtain ⟨i,j,k⟩ := far_corners (rear_support pos sm _ h).1
    exact ⟨rear_inner pos sm h,.inl k.above,.inl j.above,.inl i.above⟩
  obtain ⟨t,lo,hi,rfl⟩ := caps pos sm _ _ _ h
  have q := (rear_support pos sm _ (finish s a)).1
  have r := (rear_support pos sm _ (start s b)).1
  obtain ⟨i,j,k⟩ := far_corners q
  obtain ⟨u,v,w⟩ := far_corners r
  have l : 0 < (lead s b.owns).2 := by
    have high := (grade_range pos sm).2.2.2.2.1
    unfold lead
    split <;> simp [long,untagged] <;> linarith
  simp only [Inside,turn_bend,fourth]
  exact ⟨.inl (bend_above pos sm q.box u.1 (.inr u) pos u.above lo hi),
    .inl (bend_above pos sm k.1 r.box (.inl k) k.above l lo hi),
    .inl (bend_above pos sm j.1 w.1 (.inl j) j.above w.above lo hi),
    .inl (bend_above pos sm i.1 v.1 (.inl i) i.above v.above lo hi)⟩

theorem Inside.rotate (pt : Inside b c d a z) : Inside a b c d (turn z) := by
  obtain ⟨i,j,k,l⟩ := pt
  simp only [Inside,fourth]
  exact ⟨l,i,j,k⟩

theorem inside (pos : 0 < s) (sm : s ≤ 1/10000)
    (pt : z ∈ corners (ordinary s a b c d)) : Inside a b c d z := by
  simp only [corners,Set.mem_ofPred_eq,ordinary,List.mem_append,List.mem_map] at pt
  rcases pt with ((h|⟨x,h,rfl⟩)|⟨x,h,rfl⟩)|⟨x,h,rfl⟩
  · exact piece_inside pos sm h
  · exact .rotate (piece_inside pos sm h)
  · exact .rotate (.rotate (piece_inside pos sm h))
  · exact .rotate (.rotate (.rotate (piece_inside pos sm h)))

def InSquare (q : V2) (a b c d : Label) :=
  (-1 < q.2 ∨ q = (0,-1) ∧ AllowedMid a) ∧
  (q.1 < 1 ∨ q = (1,0) ∧ AllowedMid b) ∧
  (q.2 < 1 ∨ q = (0,1) ∧ AllowedMid c) ∧
  (-1 < q.1 ∨ q = (-1,0) ∧ AllowedMid d)

theorem InSquare.near (h : InSquare q a b c d) : Near 1 q := by
  have low {x t : ℝ} {P : Prop} (p : t < x ∨ x = t ∧ P) : t ≤ x := p.elim LT.lt.le (fun h => h.1.ge)
  have high {x t : ℝ} {P : Prop} (p : x < t ∨ x = t ∧ P) : x ≤ t := p.elim LT.lt.le (fun h => h.1.le)
  obtain ⟨i,j,k,l⟩ := h
  exact ⟨abs_le.mpr ⟨low (l.imp_right (fun h => ⟨congrArg Prod.fst h.1,h.2⟩)),
    high (j.imp_right (fun h => ⟨congrArg Prod.fst h.1,h.2⟩))⟩,
    abs_le.mpr ⟨low (i.imp_right (fun h => ⟨congrArg Prod.snd h.1,h.2⟩)),
      high (k.imp_right (fun h => ⟨congrArg Prod.snd h.1,h.2⟩))⟩⟩

theorem Inside.square (pt : Inside a b c d z) : InSquare (2*z.1/5,2*z.2/5-1) a b c d := by
  obtain ⟨i,j,k,l⟩ := pt
  simp only [InnerSide,turn,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at i j k l
  unfold InSquare
  refine ⟨?_,?_,?_,?_⟩
  · rcases i with h|⟨⟨u,v⟩,g⟩
    · exact .inl (by linarith)
    · exact .inr ⟨Prod.ext (by linarith) (by linarith),g⟩
  · rcases j with h|⟨⟨u,v⟩,g⟩
    · exact .inl (by linarith)
    · exact .inr ⟨Prod.ext (by linarith) (by linarith),g⟩
  · rcases k with h|⟨⟨u,v⟩,g⟩
    · exact .inl (by linarith)
    · exact .inr ⟨Prod.ext (by linarith) (by linarith),g⟩
  · rcases l with h|⟨⟨u,v⟩,g⟩
    · exact .inl (by linarith)
    · exact .inr ⟨Prod.ext (by linarith) (by linarith),g⟩

theorem tile_square (pos : 0 < s) (sm : s ≤ 1/10000) (pt : q ∈ tile s p E N a b c d) :
    InSquare (q-p) a b c d := by
  obtain ⟨z,hz,rfl⟩ := pt
  rw [show keyMap p E N z - p = (2*z.1/5,2*z.2/5-1) by
    apply Prod.ext <;> simp [keyMap,world,place,E,N]]
  exact (inside pos sm hz).square

theorem tile_square_neg (pos : 0 < s) (sm : s ≤ 1/10000) (pt : q ∈ tile s p (-E) (-N) a b c d) :
    InSquare (p-q) a b c d := by
  obtain ⟨z,hz,rfl⟩ := pt
  rw [show p - keyMap p (-E) (-N) z = (2*z.1/5,2*z.2/5-1) by
    apply Prod.ext <;> simp [keyMap,world,place,E,N]]
  exact (inside pos sm hz).square

end VertexDecision.Lock.Plate
