import VertexDecision.LowerSafe

noncomputable section
namespace VertexDecision.Slice
open Flare Plane
open scoped Classical

variable {I : Type}

def candidate (a b : V2) (r : Bool) : V2 :=
  if r then (b.2-a.2,a.1-b.1) else a

private theorem cross_id (n x y : V2) :
    dot2 n x * det n y - det n x * dot2 n y = sq2 n * det x y := by
  unfold sq2 dot2 det
  ring

private theorem inner_id (n x y : V2) :
    dot2 n x * dot2 n y + det n x * det n y = sq2 n * dot2 x y := by
  unfold sq2 dot2 det
  ring

theorem select_candidate [Finite I] [Nonempty I] (v : I → V2) (n : V2)
    (h : ∀ i, 0 < dot2 n (v i)) :
    ∃ i j r, ∀ k, 0 < dot2 (candidate (v i) (v j) r) (v k) := by
  let := Fintype.ofFinite I
  let f i := det n (v i) / dot2 n (v i)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have lo k := hi k (Finset.mem_univ k)
  have up k := hj k (Finset.mem_univ k)
  have z : n ≠ 0 := by
    rintro rfl
    simpa [dot2] using h i
  have p := Compass.pos z
  have eq (a b) : sq2 n * det (v a) (v b) = (f b-f a) * (dot2 n (v a) * dot2 n (v b)) := by
    rw [← cross_id]
    unfold f
    have ha := (h a).ne'
    have hb := (h b).ne'
    field_simp
  have ge (a b) (e : f a ≤ f b) : 0 ≤ det (v a) (v b) := by
    apply nonneg_of_mul_nonneg_right _ p
    rw [eq]
    exact mul_nonneg (sub_nonneg.mpr e) (mul_pos (h a) (h b)).le
  have gt (a b) (e : f a < f b) : 0 < det (v a) (v b) := by
    apply pos_of_mul_pos_right _ p.le
    rw [eq]
    exact mul_pos (sub_pos.mpr e) (mul_pos (h a) (h b))
  rcases (lo j).lt_or_eq with e|e
  · refine ⟨i,j,true,fun k => ?_⟩
    have tst : 0 < det (v i) (v k) + det (v k) (v j) := by
      rcases (lo k).lt_or_eq with u|u
      · exact add_pos_of_pos_of_nonneg (gt i k u) (ge k j (up k))
      exact add_pos_of_nonneg_of_pos (ge i k u.le) (gt k j (u.symm.trans_lt e))
    convert tst using 1
    simp [candidate,dot2,det];ring
  refine ⟨i,j,false,fun k => ?_⟩
  have u : f k = f i := le_antisymm ((up k).trans_eq e.symm) (lo k)
  have a : det n (v i) = f i * dot2 n (v i) := (div_mul_cancel₀ _ (h i).ne').symm
  have b : det n (v k) = f i * dot2 n (v k) := by rw [← u];exact (div_mul_cancel₀ _ (h k).ne').symm
  change 0 < dot2 (v i) (v k)
  apply pos_of_mul_pos_right _ p.le
  rw [← inner_id,a,b]
  have t := mul_pos (h i) (h k)
  have r := mul_nonneg (sq_nonneg (f i)) t.le
  nlinarith only [r,t]

private theorem pair_cut [Finite I] (Y : I → V2) (S T : Set I) (n : V2)
    (h : ∀ i ∈ S, ∀ j ∈ T, 0 < dot2 n (Y i-Y j)) : Strict Y S T := by
  by_cases hs : S.Nonempty
  · let := Fintype.ofFinite I
    have a0 : S.toFinset.Nonempty := by simpa
    obtain ⟨i,mem,a⟩ := Finset.exists_min_image S.toFinset (fun x => dot2 n (Y x)) a0
    have is : i ∈ S := by simpa using mem
    have a' (x) (p : x ∈ S) := a x (by simpa using p)
    by_cases ht : T.Nonempty
    · have b0 : T.toFinset.Nonempty := by simpa
      obtain ⟨j,m,b⟩ := Finset.exists_max_image T.toFinset (fun x => dot2 n (Y x)) b0
      have jt : j ∈ T := by simpa using m
      have b' (x) (p : x ∈ T) := b x (by simpa using p)
      have m : dot2 n (Y j) < dot2 n (Y i) := by
        have w := h i is j jt
        simp only [dot2,Prod.fst_sub,Prod.snd_sub] at w ⊢
        linarith
      exact ⟨n,(dot2 n (Y i)+dot2 n (Y j))/2,fun x p => by linarith [a' x p],
        fun x p => by linarith [b' x p]⟩
    exact ⟨n,dot2 n (Y i)-1,fun x p => by linarith [a' x p],fun j jt => (ht ⟨j,jt⟩).elim⟩
  exact ⟨0,1,fun i is => (hs ⟨i,is⟩).elim,fun _ _ => by simp [dot2]⟩

theorem Strict.transfer [Finite I] {Y Z : I → V2} {S T : Set I} (h : Strict Y S T)
    (test : ∀ i j k l b v w, 0 < dot2 (candidate (Y i-Y j) (Y k-Y l) b) (Y v-Y w) →
      0 < dot2 (candidate (Z i-Z j) (Z k-Z l) b) (Z v-Z w)) : Strict Z S T := by
  by_cases ok : S.Nonempty ∧ T.Nonempty
  · obtain ⟨⟨a,pa⟩,⟨b,pb⟩⟩ := ok
    let : Nonempty (S × T) := ⟨⟨a,pa⟩,⟨b,pb⟩⟩
    let v := fun x : S × T => Y x.1 - Y x.2
    obtain ⟨n,c,p,q⟩ := h
    have d (x : S × T) : 0 < dot2 n (v x) := by
      have l := p _ x.1.property
      have r := q _ x.2.property
      simp only [v,dot2,Prod.fst_sub,Prod.snd_sub] at l r ⊢
      linarith
    obtain ⟨i,j,r,g⟩ := select_candidate v n d
    exact pair_cut Z S T (candidate (Z i.1-Z i.2) (Z j.1-Z j.2) r)
      (fun a ha b hb => test _ _ _ _ _ _ _ (g (⟨a,ha⟩,⟨b,hb⟩)))
  exact pair_cut Z S T 0 (fun a ha b hb => (ok ⟨⟨a,ha⟩,⟨b,hb⟩⟩).elim)

end VertexDecision.Slice
