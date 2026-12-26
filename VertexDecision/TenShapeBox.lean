import VertexDecision.TenShapeAxis

noncomputable section
namespace VertexDecision.Ten.Shape
open Flare

theorem rays (r : ℝ) :
    U r 2 = (3/10:ℝ) • ((1,1/50):V2) ∧
    U r 2-U r 3 = (16874/6250:ℝ) • ((-1,-25/16874):V2) ∧
    U r 4-U r 3 = (2/5:ℝ) • ((1,r/50):V2) ∧
    V r 2 = (3/10:ℝ) • ((1,-r/50):V2) ∧
    V r 2-V r 3 = (27/10:ℝ) • ((-1,997/1350*r):V2) ∧
    V r 4-V r 3 = (2/5:ℝ) • ((1,-r):V2) := by
  norm_num [U,V,point,Udata,Vdata,Prod.ext_iff]
  repeat' first | constructor | ring

theorem triangle {S : Set V2} (cv : Convex ℝ S)
    {a b c z : V2} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (i : 0 < Plane.det (z-a) (c-a))
    (j : 0 < Plane.det (b-a) (z-a))
    (l : 0 < Plane.det (b-z) (c-z)) : z ∈ S := by
  let p := Plane.det (z-a) (c-a)
  let q := Plane.det (b-a) (z-a)
  let t := p+q
  let k := Plane.det (b-a) (c-a)
  have tp : 0 < t := add_pos i j
  have kt : t < k := by
    simp only [k,t,p,q,Plane.det,Prod.fst_sub,Prod.snd_sub] at l ⊢
    linarith only [l]
  have kp := tp.trans kt
  have v := cv hb hc (div_nonneg i.le tp.le) (div_nonneg j.le tp.le)
    (by change p/t+q/t=1; rw [← add_div,div_self tp.ne'])
  have h := cv v ha (div_nonneg tp.le kp.le)
    (sub_nonneg.mpr ((div_le_one kp).mpr kt.le)) (by ring)
  change (t/k) • ((p/t) • b+(q/t) • c)+(1-t/k) • a ∈ S at h
  have eq : (t/k) • ((p/t) • b+(q/t) • c)+(1-t/k) • a = z := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> field_simp <;>
      simp only [t,k,p,q,Plane.det,Prod.fst_sub,Prod.snd_sub] <;> ring
  exact eq ▸ h

theorem U_contains {S : Set V2} {r : ℝ} (cv : Convex ℝ S) (keep : ∀ i, U r i ∈ S) :
    Contains S := by
  intro x y xl xh yl yh
  apply triangle cv (keep 0) (keep 8) (keep 5) <;>
    norm_num [Plane.det,U,point,Udata] <;> linarith only [xl,xh,yl,yh]

theorem V_contains {S : Set V2} {r : ℝ} (cv : Convex ℝ S) (keep : ∀ i, V r i ∈ S) :
    Contains S := by
  intro x y xl xh yl yh
  apply triangle cv (keep 0) (keep 7) (keep 5) <;>
    norm_num [Plane.det,V,point,Vdata] <;> linarith only [xl,xh,yl,yh]

structure Certificate {n : ℕ} [NeZero n] (f : Fin n → V2) (q : Fin n) (a : V2) : Prop where
  arity : (Set.range f).ncard = n
  turns : Clockwise f
  corners : Extreme (Set.range f)
  width : ExceedsWidth (convexHull ℝ (Set.range f)) (237/100)
  axis : AxisOK f q a
  probes : Contains (convexHull ℝ (Set.range f))

theorem plates {r : ℝ} (pos : 0 < r) (hi : r ≤ 1/20000) :
    Certificate (U r) 3 (Narrow.axis (-(7/5000))) ∧
    Certificate (V r) 3 (Narrow.axis (8/5*r)) := by
  have u (i) : U r i ∈ convexHull ℝ (Set.range (U r)) :=
    subset_convexHull ℝ _ (Set.mem_range_self i)
  have v (i) : V r i ∈ convexHull ℝ (Set.range (V r)) :=
    subset_convexHull ℝ _ (Set.mem_range_self i)
  exact ⟨⟨(arities r).1,U_clockwise pos hi,U_extreme pos hi,U_wide u,
    U_projection pos hi,U_contains (convex_convexHull ℝ _) u⟩,
    ⟨(arities r).2,V_clockwise pos hi,V_extreme pos hi,V_wide hi v,
      V_projection pos hi,V_contains (convex_convexHull ℝ _) v⟩⟩

end VertexDecision.Ten.Shape
