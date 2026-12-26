import VertexDecision.WallCopy

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Plane Cell DiskSection

variable {F : Strip} {C : Frame} {d α h r ε B : ℝ} {a x : V2}

def side (b : Bool) (o v : V2) := polarity b * (v.2-o.2)

def spread (b : Bool) (o v : V2) : V2 :=
  (o.1 + (polarity b*v.1+v.2)/Real.sqrt 2,
   o.2 + polarity b*(polarity b*v.1-v.2)/Real.sqrt 2)

theorem spread_distance (b : Bool) (o x y : V2) :
    sq2 (spread b o x-spread b o y) = sq2 (x-y) := by
  have u : 0 < Real.sqrt 2 := by positivity
  have v : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  cases b <;> norm_num [spread,polarity,sq2,dot2] <;> field_simp <;>
    rw [v] <;> ring

theorem spread_zero (b : Bool) (o : V2) : spread b o 0 = o := by
  simp [spread]

theorem spread_side (b : Bool) (o v : V2) :
    side b o (spread b o v) = dot2 (Strip.axis b 1) v / Real.sqrt 2 := by
  cases b <;> simp [side,spread,Strip.axis,dot2,polarity] <;> ring

theorem Lip.box (s : Small α h r) (k : h ≤ 1/2) (p : Lip α h r x) :
    0 ≤ x.1 ∧ x.1 ≤ 1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 0 := by
  rcases p with rfl|rfl|⟨t,g,rfl⟩
  · norm_num
  · norm_num
  obtain ⟨u,v⟩ := g.range s
  obtain ⟨l,w⟩ := bulge_size s.weak s.mild u v
  refine ⟨u.le,v.le,?_,?_⟩
  · change -1 ≤ -h*bulge r t
    nlinarith [s.rise]
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.rise.le) (by linarith)

theorem clearance (g : F.Stable α h r ε) (w : F.width ≤ 1) (k : h ≤ 1/2)
    (e : ε ≤ 1/16) (l : Rail a α) (b : 1 ≤ B) (z : 4*(B+1) ≤ a.2)
    (p : Lip α h r x) :
    |(F.map x-F.map a).1|+2*B ≤ -(F.map x-F.map a).2 := by
  obtain ⟨u,v,j,i⟩ := p.box g.small k
  obtain ⟨t,y,r⟩ := l
  have m := mul_le_mul_of_nonneg_left u F.pos.le
  have n := mul_le_mul_of_nonneg_left v F.pos.le
  have f := mul_le_mul_of_nonneg_left y F.pos.le
  have o := mul_le_mul_of_nonneg_left r F.pos.le
  have a' := mul_lt_mul_of_pos_right g.slope t
  have s := mul_le_mul_of_nonneg_right e t.le
  have h' : |F.shift*(x.2-a.2)| ≤ 1/16*(1+a.2) := by
    rw [abs_mul]
    exact mul_le_mul (g.slip.le.trans e) (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_nonneg _) (by norm_num)
  obtain ⟨h₀,h₁⟩ := abs_le.mp h'
  have c := mul_le_mul_of_nonneg_right F.high (sub_nonneg.mpr (i.trans t.le))
  rw [← le_sub_iff_add_le,abs_le]
  simp only [Prod.fst_sub,Prod.snd_sub,Strip.map]
  constructor <;> linarith

theorem far (g : F.Stable α h r ε) (w : F.width ≤ 1) (k : h ≤ 1/2)
    (e : ε ≤ 1/16) (l : Rail a α) (b : 1 ≤ B) (z : 4*(B+1) ≤ a.2)
    (p : Lip α h r x) (i : Bool) (o : V2) :
    (spread i o (F.map x-F.map a)).1 ≤ o.1 ∧
    B ≤ side i o (spread i o (F.map x-F.map a)) := by
  have t := clearance g w k e l b z p
  let v := F.map x-F.map a
  have j : |polarity i*v.1|+2*B ≤ -v.2 := by rw [abs_mul,unit,one_mul]; exact t
  have u : 0 < Real.sqrt 2 := by positivity
  have f : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  constructor
  · exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (by linarith [le_abs_self (polarity i*v.1)] : polarity i*v.1 + v.2 ≤ 0) u.le)
  rw [spread_side]
  apply (le_div_iff₀ u).mpr
  change B * Real.sqrt 2 ≤ polarity i*v.1 + -1*v.2
  linarith [neg_le_abs (polarity i*v.1),mul_le_mul_of_nonneg_left f (by linarith : 0 ≤ B)]

end VertexDecision.Cap.WallLine
