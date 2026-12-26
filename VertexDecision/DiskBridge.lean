import VertexDecision.DiskStrictPath
import VertexDecision.RetreatCircle

noncomputable section
namespace VertexDecision.DiskStrict
open Flare Branches Cell

variable {u v p q a b : V2} {S : Set V2} {M t : ℝ}

structure Bridge (S : Set V2) (p q : V2) (M : ℝ) : Prop where
  start : p ∈ S
  finish : q ∈ S
  diff : p ≠ q
  floor : ∀ x ∈ S, p.2 ≤ x.2
  ceiling : ∃ s, |s| ≤ 1/(1000*M) ∧ ∀ x ∈ S, dot2 (s,1) x ≤ dot2 (s,1) q

theorem stand {n m : V2} (d : dot2 n m < 0)
    (e : |Plane.det n m| ≤ 1/(1000*M) * (-dot2 n m)) :
    ∃ (R : Turn) (s : ℝ), |s| ≤ 1/(1000*M) ∧
      (∀ x y, dot2 n x ≤ dot2 n y → (R.move u y).2 ≤ (R.move u x).2) ∧
      (∀ x y, dot2 m x ≤ dot2 m y → dot2 (s,1) (R.move u x) ≤ dot2 (s,1) (R.move u y)) := by
  let l := Real.sqrt (sq2 n)
  have g : 0 < sq2 n := by
    have z : 0 < sq2 n * sq2 m := by
      rw [← Retreat.lagrange]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero d.ne) (sq_nonneg _)
    exact pos_of_mul_pos_left z (by unfold sq2 dot2; nlinarith [sq_nonneg m.1,sq_nonneg m.2])
  have lp : 0 < l := Real.sqrt_pos.mpr g
  have k : l^2 = sq2 n := Real.sq_sqrt g.le
  let R : Turn := ⟨-n.2/l,-n.1/l,by
    rw [div_pow,div_pow,← add_div,neg_sq,neg_sq,div_eq_one_iff_eq (by positivity),k]
    simp [sq2,dot2]; ring⟩
  let c := -dot2 n m
  have cp : 0 < c := neg_pos.mpr d
  let s := Plane.det n m / c
  refine ⟨R,s,?_,?_,?_⟩
  · unfold s
    rw [abs_div,abs_of_pos cp,div_le_iff₀ cp]
    exact e
  · intro x y le
    simp only [R,Turn.move,Turn.act,Prod.fst_sub,Prod.snd_sub]
    field_simp
    unfold dot2 at le
    linarith only [le]
  have proj (x : V2) : c * dot2 (s,1) (R.move u x) = l * dot2 m (x-u) := by
    simp only [R,s,Turn.move,Turn.act,dot2,one_mul]
    field_simp
    simp only [c,Plane.det,dot2,Prod.fst_sub,Prod.snd_sub,sq2] at k ⊢
    linear_combination -(m.1*(x.1-u.1)+m.2*(x.2-u.2))*k
  intro x y le
  apply le_of_mul_le_mul_left _ cp
  rw [proj,proj]
  apply mul_le_mul_of_nonneg_left _ lp.le
  simp only [dot2,Prod.fst_sub,Prod.snd_sub] at le ⊢
  linarith only [le]

theorem rotate_bridge (h : Almost S u v (1/(1000*M))) (ne : u ≠ v) :
    ∃ R : Turn, Bridge (convexHull ℝ (R.move u '' S)) 0 (R.move u v) M := by
  obtain ⟨n,m,f,g,d,e⟩ := h
  obtain ⟨R,s,small,a,b⟩ := stand (u:=u) d e
  refine ⟨R,?_⟩
  rw [R.hull]
  have left := f.hull
  have right := g.hull
  refine ⟨⟨u,left.1,R.base _⟩,⟨v,right.1,rfl⟩,?_,?_,s,small,?_⟩
  · intro eq
    apply ne
    exact R.injective u ((R.base u).trans eq)
  · rintro _ ⟨x,hx,rfl⟩
    simpa only [R.base] using a x u (left.2.2 x hx)
  rintro _ ⟨x,hx,rfl⟩
  exact b x v (right.2.2 x hx)

end VertexDecision.DiskStrict
