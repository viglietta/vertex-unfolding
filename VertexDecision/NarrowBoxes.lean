import VertexDecision.NarrowHands

noncomputable section
namespace VertexDecision.Narrow
open Flare Branches

def tipCorner : V2 := (5,-37/500)

def Bounds (S : Set V2) : Prop :=
  d ∈ S ∧ w ∈ S ∧ tipCorner ∈ S

private theorem component {n x y : ℝ} (h : 0 ≤ n ∧ x < y ∨ n ≤ 0 ∧ y < x) :
    n*x ≤ n*y ∧ (n*x = n*y → n = 0) := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨mul_le_mul_of_nonneg_left b.le a,fun e =>
      Classical.byContradiction fun nz => b.ne (mul_left_cancel₀ nz e)⟩
  exact ⟨mul_le_mul_of_nonpos_left b.le a,fun e =>
    Classical.byContradiction fun nz => b.ne (mul_left_cancel₀ nz e.symm)⟩

private theorem diagonal {p n q : V2} (nz : n ≠ 0)
    (x : 0 ≤ n.1 ∧ p.1 < q.1 ∨ n.1 ≤ 0 ∧ q.1 < p.1)
    (y : 0 ≤ n.2 ∧ p.2 < q.2 ∨ n.2 ≤ 0 ∧ q.2 < p.2) :
    dot2 n p < dot2 n q := by
  obtain ⟨h,i⟩ := component x
  obtain ⟨k,l⟩ := component y
  unfold dot2
  by_contra! e
  exact nz (Prod.ext (i (by linarith only [h,k,e])) (l (by linarith only [h,k,e])))

theorem box_support {p n : V2} {u : ℝ} (hp : box p) (nz : n ≠ 0)
    (hd : dot2 n d ≤ u) (hw : dot2 n w ≤ u) (ht : dot2 n tipCorner ≤ u) :
    dot2 n p < u := by
  obtain ⟨x,y,l,h⟩ := hp
  rcases le_total 0 n.1 with a|a <;> rcases le_total 0 n.2 with b|b
  · apply lt_of_lt_of_le _ ht
    exact diagonal nz (.inl ⟨a,by unfold tipCorner; dsimp; linarith⟩)
      (.inl ⟨b,by unfold tipCorner; dsimp; linarith⟩)
  · let q : V2 := (78/100:ℝ) • tipCorner + (22/100:ℝ) • w
    have enough : dot2 n q ≤ u := by
      simp only [q,tipCorner,w,dot2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul] at ht hw ⊢
      linarith only [ht,hw]
    apply lt_of_lt_of_le _ enough
    exact diagonal nz (.inl ⟨a,by norm_num [q,tipCorner,w]; linarith⟩)
      (.inr ⟨b,by norm_num [q,tipCorner,w]; linarith⟩)
  · apply lt_of_lt_of_le _ hd
    exact diagonal nz (.inr ⟨a,by norm_num [d]; linarith⟩)
      (.inl ⟨b,by norm_num [d]; linarith⟩)
  apply lt_of_lt_of_le _ hw
  exact diagonal nz (.inr ⟨a,by norm_num [w]; linarith⟩)
    (.inr ⟨b,by norm_num [w]; linarith⟩)

def LinearParts (F : V2 → V2) : Prop :=
  ∀ n : V2, ∃ (m : V2) (c : ℝ), ∀ p, dot2 n (F p) = dot2 m p + c

private theorem fwd_parts (f : Bool) (a : Turn) : LinearParts (forward f a) := by
  intro n
  refine ⟨(signX f (n.1*a.c+n.2*a.s),n.1*a.s-n.2*a.c),dot2 n (forward f a 0),fun p => ?_⟩
  cases f <;> simp [dot2,signX,forward,Turn.act] <;> ring

private theorem interior_test {F : V2 → V2} {S : Set V2} {n p : V2} {u : ℝ}
    (surj : Function.Surjective F) (lin : LinearParts F) (ok : Bounds S)
    (hp : box p) (nz : n ≠ 0) (test : ∀ q ∈ S, dot2 n (F q) ≤ u) :
    dot2 n (F p) < u := by
  obtain ⟨m,c,h⟩ := lin n
  have ne : m ≠ 0 := by
    intro e
    subst m
    have same (v : V2) : dot2 n v = c := by
      obtain ⟨q,rfl⟩ := surj v
      simpa [dot2] using h q
    have o := same 0
    have x := same (1,0)
    have y := same (0,1)
    simp [dot2] at o x y
    exact nz (Prod.ext (x.trans o.symm) (y.trans o.symm))
  have lower (q : V2) (hq : q ∈ S) : dot2 m q ≤ u-c :=
    le_sub_iff_add_le.mpr ((h q).symm.trans_le (test q hq))
  rw [h]
  exact lt_sub_iff_add_lt.mp (box_support hp ne (lower _ ok.1)
    (lower _ ok.2.1) (lower _ ok.2.2))

def AnyPair (a b : Turn) (f g : Bool) (r : ℝ) (S : Set V2) : Prop :=
  ∃ (n : V2) (t : ℝ), n ≠ 0 ∧ (∀ z ∈ S, dot2 n z ≤ t) ∧
    ∀ i, t ≤ dot2 n (forward g b (forward f a (vertex r i)))

theorem hands {a b : Turn} {f g : Bool} {r : ℝ} {S : Set V2} (ok : Bounds S)
    (left : Close a) (right : Close b) (sep : AnyPair a b f g r S) :
    f = false ∧ g = false := by
  by_contra! h
  have bad : f = true ∨ g = true := by cases f <;> cases g <;> simp_all
  obtain ⟨l,k⟩ := probes left right bad
  obtain ⟨n,t,nz,cut,hi⟩ := sep
  have low := box_support k nz (cut _ ok.1) (cut _ ok.2.1) (cut _ ok.2.2)
  let F := forward g b ∘ forward f a
  have surj : Function.Surjective F := fun z =>
    ⟨inverse f a (inverse g b z),by simp [F,inverse_ok]⟩
  have lin : LinearParts F := by
    intro v
    obtain ⟨m,c,e⟩ := fwd_parts g b v
    obtain ⟨w,q,d⟩ := fwd_parts f a m
    exact ⟨w,q+c,fun p => by simp only [F,Function.comp_apply,e,d,add_assoc]⟩
  have in_row : Bounds (Set.range (vertex r)) := by
    refine ⟨⟨0,?_⟩,⟨7,?_⟩,⟨5,?_⟩⟩ <;> norm_num [vertex,model,changeY,d,w,tipCorner]
  have test : ∀ q ∈ Set.range (vertex r), dot2 (-n) (F q) ≤ -t := by
    rintro _ ⟨i,rfl⟩
    have g' := hi i
    simp only [dot2,F,Function.comp_apply,Prod.fst_neg,Prod.snd_neg] at g' ⊢
    linarith only [g']
  have high := interior_test surj lin in_row l (neg_ne_zero.mpr nz) test
  simp only [F,Function.comp_apply,inverse_ok,dot2,Prod.fst_neg,Prod.snd_neg] at high
  unfold dot2 at low
  linarith only [high,low]

end VertexDecision.Narrow
