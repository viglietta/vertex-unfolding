import VertexDecision.Segments

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

def Wedge (n a b d : V2) :=
  0 < dot2 n d ∧ 0 ≤ det a d ∧ 0 ≤ det d b

structure Chain (n a b x y : V2) (xs : List V2) : Prop where
  first : 0 < dot2 n a
  last : 0 < dot2 n b
  span : Wedge n a b (y-x)
  middle : ∀ p ∈ xs, Wedge n a b (p-x) ∧ Wedge n a b (y-p) ∧ 0 < det (p-x) (y-p)
  all : Along (fun p q => Wedge n a b (q-p) ∧ StrictSide (corners (x :: y :: xs)) p q)
    x (xs ++ [y])

variable {n a b c d x y z p q u v : V2} {xs ys : List V2}

theorem Along.mono {R S : V2 → V2 → Prop} (h : Along R x xs)
    (f : ∀ p q, R p q → S p q) : Along S x xs := by
  simpa using Along.map id f h

private theorem trans_det (n u v x : V2) :
    det u x * dot2 n v = det u v * dot2 n x + dot2 n u * det v x := by
  unfold det dot2
  ring

private theorem cmp (hu : 0 < dot2 n u) (hv : 0 < dot2 n v) (hx : 0 < dot2 n x)
    (h : 0 ≤ det u v) (k : 0 ≤ det v x) : 0 ≤ det u x := by
  apply nonneg_of_mul_nonneg_left _ hv
  rw [trans_det]
  exact add_nonneg (mul_nonneg h hx.le) (mul_nonneg hu.le k)

private theorem disjoint_cones (pos : 0 < dot2 n b) (q : 0 < dot2 n c)
    (cross : 0 < det b c) (h : Wedge n a b u) (k : Wedge n c d v) :
    0 < det u v := by
  have t : 0 < det u c := by
    apply pos_of_mul_pos_left _ pos.le
    rw [trans_det]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h.2.2 q.le) (mul_pos h.1 cross)
  apply pos_of_mul_pos_left _ q.le
  rw [trans_det]
  exact add_pos_of_pos_of_nonneg (mul_pos t k.1) (mul_nonneg h.1.le k.2.1)

private theorem add_wedge (h : Wedge n a b u) (k : Wedge n a b v) :
    Wedge n a b (u+v) := by
  simp only [Wedge,det,dot2,Prod.fst_add,Prod.snd_add] at h k ⊢
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem pivot {S : Set V2} (h : StrictSide S p q) (hz : z ∈ S) :
    0 ≤ det (q-p) (z-p) := by
  rcases h _ hz with rfl|rfl|e
  · simp [det]
  · simp [det,mul_comm]
  · exact e.le

theorem single (h : 0 < dot2 n (y-x)) : Chain n (y-x) (y-x) x y [] := by
  have m : Wedge n (y-x) (y-x) (y-x) := by simp [Wedge,h,det,mul_comm]
  refine ⟨h,h,m,by simp,?_⟩
  simp [Along,m,StrictSide,corners]

theorem Chain.join (l : Chain n a b x y xs) (r : Chain n c d y z ys)
    (cross : 0 < det b c) : Chain n a d x z (xs ++ y :: ys) := by
  have lt (u v : V2) := fun (hu : Wedge n a b u) (hv : Wedge n c d v) =>
    disjoint_cones l.last r.first cross hu hv
  have up {u : V2} (hu : Wedge n a b u) : Wedge n a d u :=
    ⟨hu.1,hu.2.1,cmp hu.1 r.span.1 r.last (lt _ _ hu r.span).le r.span.2.2⟩
  have down {v : V2} (hv : Wedge n c d v) : Wedge n a d v :=
    ⟨hv.1,cmp l.first l.span.1 hv.1 l.span.2.1 (lt _ _ l.span hv).le,hv.2.2⟩
  have sum {p q : V2} (hu : Wedge n a b (y-p)) (hv : Wedge n c d (q-y)) :
      Wedge n a d (q-p) := by
    simpa only [sub_add_sub_cancel] using add_wedge (down hv) (up hu)
  refine ⟨l.first,r.last,sum l.span r.span,?_,?_⟩
  · intro p hp
    simp only [List.mem_append,List.mem_cons] at hp
    rcases hp with h|rfl|h
    · obtain ⟨i,j,k⟩ := l.middle _ h
      have u := lt _ _ i r.span
      refine ⟨up i,sum j r.span,?_⟩
      simp only [det,Prod.fst_sub,Prod.snd_sub] at k u ⊢
      linarith
    · exact ⟨up l.span,down r.span,lt _ _ l.span r.span⟩
    · obtain ⟨i,j,k⟩ := r.middle _ h
      have u := lt _ _ l.span j
      refine ⟨sum l.span i,down j,?_⟩
      simp only [det,Prod.fst_sub,Prod.snd_sub] at k u ⊢
      linarith
  · rw [List.append_assoc]
    apply Along.join
    · apply l.all.mono
      rintro p q ⟨i,j⟩
      refine ⟨up i,?_⟩
      intro w hw
      have cases : w ∈ corners (x :: y :: xs) ∨ Wedge n c d (w-y) := by
        simp only [corners,Set.mem_ofPred_eq,List.mem_cons,List.mem_append] at hw ⊢
        rcases hw with rfl|rfl|h|rfl|h
        · exact .inl (.inl rfl)
        · exact .inr r.span
        · exact .inl (.inr (.inr h))
        · exact .inl (.inr (.inl rfl))
        · exact .inr (r.middle _ h).1
      rcases cases with m|m
      · exact j _ m
      right; right
      have k := pivot j (z := y) (by simp [corners])
      have u := lt _ _ i m
      simp only [det,Prod.fst_sub,Prod.snd_sub] at k u ⊢
      linarith
    · apply r.all.mono
      rintro p q ⟨i,j⟩
      refine ⟨down i,?_⟩
      intro w hw
      have cases : w ∈ corners (y :: z :: ys) ∨ Wedge n a b (y-w) := by
        simp only [corners,Set.mem_ofPred_eq,List.mem_cons,List.mem_append] at hw ⊢
        rcases hw with rfl|rfl|h|rfl|h
        · exact .inr l.span
        · exact .inl (.inr (.inl rfl))
        · exact .inr (l.middle _ h).2.1
        · exact .inl (.inl rfl)
        · exact .inl (.inr (.inr h))
      rcases cases with m|m
      · exact j _ m
      right; right
      have k := pivot j (z := y) (by simp [corners])
      have u := lt _ _ m i
      simp only [det,Prod.fst_sub,Prod.snd_sub] at k u ⊢
      linarith

private theorem cross_line (h : 0 < dot2 n (q-p)) (a : 0 < dot2 n (y-x))
    (b : 0 < dot2 n (y-z)) (c : 0 < dot2 n (z-x))
    (l : 0 ≤ det (q-p) (x-p)) (r : 0 ≤ det (q-p) (y-p))
    (k : 0 < det (z-y) (x-z)) : 0 < det (q-p) (z-p) := by
  have eq : dot2 n (y-x) * det (q-p) (z-p) =
      dot2 n (y-z) * det (q-p) (x-p) + dot2 n (z-x) * det (q-p) (y-p) +
      dot2 n (q-p) * det (z-y) (x-z) := by
    simp [dot2,det]
    ring
  apply pos_of_mul_pos_right _ a.le
  rw [eq]
  exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg b.le l) (mul_nonneg c.le r))
    (mul_pos h k)

private theorem whole_path {S : Set V2}
    (l : Chain n a b x y xs) (r : Chain (-n) c d y x ys)
    (sub : ∀ z ∈ S, z ∈ corners (x :: y :: xs) ∨ z ∈ ys) :
    Along (StrictSide S) x (xs ++ [y]) := by
  apply l.all.mono
  rintro p q ⟨i,j⟩ z hz
  rcases sub _ hz with t|t
  · exact j _ t
  obtain ⟨u,v,k⟩ := r.middle _ t
  have m := u.1
  have n' := v.1
  have e : 0 < dot2 n (y-z) := by simp [dot2] at m ⊢; linarith
  have f : 0 < dot2 n (z-x) := by simp [dot2] at n' ⊢; linarith
  exact .inr (.inr (cross_line i.1 l.span.1 e f
    (pivot j (by simp [corners])) (pivot j (by simp [corners])) k))

theorem Chain.close (l : Chain n a b x y xs) (r : Chain (-n) c d y x ys) :
    Around (StrictSide (corners (x :: (xs ++ y :: ys)))) x (xs ++ y :: ys) := by
  unfold Around
  rw [List.append_assoc,List.cons_append]
  apply Along.join
  · apply whole_path l r
    intro z hz
    simp [corners] at hz ⊢
    tauto
  · apply whole_path r (show Chain (- -n) a b x y xs by simpa)
    intro z hz
    simp [corners] at hz ⊢
    tauto

end VertexDecision.Lock.Plate
