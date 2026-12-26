import VertexDecision.UniversalSupplyBarBounds

noncomputable section
namespace VertexDecision.Universal.Supply.Bank
open Flare
open VertexDecision.Universal.Bar (Node localPoint)

variable {A B : Set V2} {x y d : V2} {i j : Node} {b : Bool}

def Split (A B : Set V2) :=
  ∃ n : V2, ∃ r : ℝ, n ≠ 0 ∧ (∀ p ∈ A, dot2 n p ≤ r) ∧ ∀ q ∈ B, r ≤ dot2 n q

theorem Split.symm (h : Split A B) : Split B A := by
  obtain ⟨n,r,v,l,g⟩ := h
  refine ⟨-n,-r,neg_ne_zero.mpr v,?_,?_⟩
  · intro q hq
    have k := g q hq
    simp [dot2] at k ⊢
    linarith
  intro p hp
  have k := l p hp
  simp [dot2] at k ⊢
  linarith

theorem row_split {t : ℝ} (a : ∀ p ∈ A, p.2 ≤ t) (b : ∀ p ∈ B, t ≤ p.2) : Split A B :=
  ⟨(0,1),t,by simp,by simpa [dot2] using a,by simpa [dot2] using b⟩

theorem col_split {t : ℝ} (a : ∀ p ∈ A, p.1 ≤ t) (b : ∀ p ∈ B, t ≤ p.1) : Split A B :=
  ⟨(1,0),t,by simp,by simpa [dot2] using a,by simpa [dot2] using b⟩

def rack (x : V2) (b : Bool) (i : Node) : Set V2 :=
  {p | ∃ q ∈ SocketBlock.corners b i, p = x + localPoint q}

theorem limits (h : y ∈ rack x b i) :
    (x.1 + (((rect i).flip b).x0:ℝ)/8 ≤ y.1 ∧ y.1 ≤ x.1 + (((rect i).flip b).x1:ℝ)/8) ∧
    (x.2 + (((rect i).flip b).y0:ℝ)/8 ≤ y.2 ∧ y.2 ≤ x.2 + (((rect i).flip b).y1:ℝ)/8) := by
  obtain ⟨q,k,rfl⟩ := h
  obtain ⟨l,r,a,t⟩ := inside (bounds b i q k)
  simp only [Prod.fst_add,Prod.snd_add]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem rack_pair (x : V2) (b : Bool) (h : i ≠ j) : Split (rack x b i) (rack x b j) := by
  have step {a b : ℤ} {x : ℝ} (l : a ≤ b) : x+(a:ℝ)/8 ≤ x+(b:ℝ)/8 :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast l) (by norm_num))
  rcases flip_clear b i j h with k|k|k|k
  · exact col_split (fun _ p => (limits p).1.2) (fun _ p => (step k).trans (limits p).1.1)
  · exact (col_split (A:=rack x b j) (B:=rack x b i) (fun _ p => (limits p).1.2)
      (fun _ p => (step k).trans (limits p).1.1)).symm
  · exact row_split (fun _ p => (limits p).2.2) (fun _ p => (step k).trans (limits p).2.1)
  exact (row_split (A:=rack x b j) (B:=rack x b i) (fun _ p => (limits p).2.2)
    (fun _ p => (step k).trans (limits p).2.1)).symm

theorem low (h : y ∈ rack 0 false i) : y.2 ≤ 2 := by
  have k : ((rect i).y1:ℝ) ≤ 16 := by exact_mod_cast (classifies i).2.1
  have r := (limits h).2.2
  simp only [Box.flip,Bool.false_eq_true,ite_false,Prod.snd_zero] at r
  linarith

theorem high (h : y ∈ rack d true i) : d.2-2 ≤ y.2 := by
  have k : ((rect i).y1:ℝ) ≤ 16 := by exact_mod_cast (classifies i).2.1
  have r := (limits h).2.1
  simp only [Box.flip,ite_true,Int.cast_neg] at r
  linarith

theorem opposite (hd : 99 ≤ d.2) (i j : Node) : Split (rack 0 false i) (rack d true j) := by
  apply row_split (fun _ p => low p)
  intro y h
  linarith only [high h,hd]

theorem remote (a : outer (rect i))
    (hor : ∀ y ∈ B, |y.1-x.1| ≤ 1)
    (ver : ∀ y ∈ B, if b then y.2 ≤ x.2+1 else x.2-1 ≤ y.2) : Split (rack x b i) B := by
  rcases a with k|k|k
  · have q : ((rect i).x1:ℝ) ≤ -8 := by exact_mod_cast k
    apply col_split (t:=x.1-1)
    · intro y h
      have m := (limits h).1.2
      cases b <;> simp [Box.flip] at m <;> linarith
    intro y h
    linarith only [(abs_le.mp (hor y h)).1]
  · have q : 8 ≤ ((rect i).x0:ℝ) := by exact_mod_cast k
    apply Split.symm
    apply col_split (t:=x.1+1)
    · intro y h
      linarith only [(abs_le.mp (hor y h)).2]
    intro y h
    have m := (limits h).1.1
    cases b <;> simp [Box.flip] at m <;> linarith
  have q : ((rect i).y1:ℝ) ≤ -8 := by exact_mod_cast k
  cases b
  · apply row_split (t:=x.2-1) _ ver
    intro y h
    have m := (limits h).2.2
    simp [Box.flip] at m
    linarith
  apply Split.symm
  apply row_split (t:=x.2+1) ver
  intro y h
  have m := (limits h).2.1
  simp [Box.flip] at m
  linarith

end VertexDecision.Universal.Supply.Bank
