import VertexDecision.LayoutWidth
import VertexDecision.CompileClock

namespace VertexDecision.Scan
open Cap Cap.Pins Tilt DiskSection.Alg

variable {R U K : Type} {n f a : ℕ}
    {C M : R → P2} {F : U → P2} {d : ℚ}

theorem pairQ_sized {x y : P2} (p : SmallRat2 n (real2 x)) (q : SmallRat2 n (real2 y)) :
    Sized n (pairQ x y) := by
  have j := (Sized.leaf (r:=x.1) p.1).sub (Sized.leaf (r:=y.1) q.1)
  have k := (Sized.leaf (r:=x.2) p.2).sub (Sized.leaf (r:=y.2) q.2)
  exact (j.mul j).add (k.mul k)

theorem pairQ_bits {x y : P2} (p : SmallRat2 n (real2 x)) (q : SmallRat2 n (real2 y)) :
    SmallRat (4*(n+n+1)+1) ((pairQ x y).val:ℝ) := by
  change SmallRat _ ((((x.1-y.1)*(x.1-y.1)+(x.2-y.2)*(x.2-y.2)):ℚ):ℝ)
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub]
  exact (p.sub q).sq

theorem radius_prefix [Fintype R] (p : ∀ i, SmallRat2 n (real2 (C i))) (u : ℕ)
    (I J : Finset R) :
    (∀ i, SmallRat ((4*(n+n+1)+2)*Fintype.card R)
      ((∑ j ∈ J, (pairQ (C i) (C j)).val:ℚ):ℝ)) ∧
    SmallRat (radiusBits n (Fintype.card R) u)
      ((∑ i ∈ I, ∑ j ∈ J, (pairQ (C i) (C j)).val:ℚ):ℝ) := by
  have one (i) : SmallRat ((4*(n+n+1)+2)*Fintype.card R)
      ((∑ j ∈ J, (pairQ (C i) (C j)).val:ℚ):ℝ) := by
    rw [Rat.cast_sum]
    exact (SmallRat.sum J (fun j _ => pairQ_bits (p i) (p j))).mono
      (Nat.mul_le_mul_left _ (Finset.card_le_univ _))
  refine ⟨one,?_⟩
  rw [Rat.cast_sum]
  exact (SmallRat.sum I (fun i _ => one i)).mono ((Nat.mul_le_mul_left _
    (Finset.card_le_univ _)).trans (by unfold radiusBits;omega))

theorem planQ_sized {x y : P2} (h : SmallRat n (d:ℝ)) (p : SmallRat2 n (real2 x))
    (q : SmallRat2 n (real2 y)) : Sized3 n (planQ d x y) := by
  have z := Sized.leaf h
  have j := Sized.one (n:=n)
  have k : Sized n (Q.read 2) := by simpa using (Sized.nat 2 (n:=n) (by decide))
  have i := Sized.leaf (r:=x.1) p.1
  have b := Sized.leaf (r:=x.2) p.2
  have s := Sized.leaf (r:=y.1) q.1
  have t := Sized.leaf (r:=y.2) q.2
  have w := ((i.mul s).add (b.mul t)).div (j.add ((z.mul z).mul ((i.mul i).add (b.mul b))))
  have v := t.sub (((k.mul (z.mul z)).mul b).mul w)
  have u := j.sub (z.mul z)
  have e := j.add (z.mul z)
  exact ⟨s.sub (((k.mul (z.mul z)).mul i).mul w),v.add (u.mul w),
    ((sized_neg (u.div e)).mul v).add (((k.mul z).div e).mul ((k.mul z).mul w))⟩

variable [DecidableEq U] [DecidableEq K] (A : Pins U K R) (es : List K)

theorem jump_bits (h : SmallRat a (d:ℝ)) (c : ∀ x, SmallRat2 n (real2 (M x)))
    (p : ∀ u, SmallRat2 f (real2 (F u))) (x : R) (k : K) :
    SmallRat3 (2*Tilt.planBits a f n+1) (real3 (jumpClock A es M F d x k).1) := by
  simp only [jumpClock,planQ_eq]
  split
  · rw [map_zero]
    exact SmallRat3.zero _
  rw [map_sub,real_plan,real_plan,two_mul]
  exact (Tilt.plan_cost h (p _) (c _)).sub (Tilt.plan_cost h (p _) (c _))

theorem project_prefix [Fintype K] (h : SmallRat a (d:ℝ))
    (c : ∀ x, SmallRat2 n (real2 (M x)))
    (p : ∀ u, SmallRat2 f (real2 (F u))) (x : R) (I : Finset K) :
    let u := ∑ k ∈ I, (jumpClock A es M F d x k).1
    SmallRat3 ((2*Tilt.planBits a f n+2)*Fintype.card K) (real3 u) ∧
      SmallRat3 (layoutBits a f n (Fintype.card K))
        (real3 (output (planQ d (F (A.owner x)) (M x))+u)) := by
  intro u
  have l : SmallRat3 ((2*Tilt.planBits a f n+2)*Fintype.card K) (real3 u) := by
    unfold u
    rw [map_sum]
    exact (SmallRat3.sum I (fun k _ => jump_bits A es h c p x k)).mono
      (Nat.mul_le_mul_left _ (Finset.card_le_univ _))
  refine ⟨l,?_⟩
  rw [map_add,planQ_eq,real_plan]
  exact (Tilt.plan_cost h (p _) (c _)).add l

end VertexDecision.Scan
