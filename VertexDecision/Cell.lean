import Flare.Interior

noncomputable section
namespace VertexDecision.Cell
open Flare Flare.Plane

def turn (p a b : V2) := det (a-p) (b-p)

def Along (p a x : V2) := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = p + t • (a-p)

def Fan (p a b c : V2) := 0 < turn p a b ∧ 0 < turn p b c ∧ 0 < turn p c a

variable {p a b c u v w x y z : V2}

theorem Along.reverse (h : Along p a u) : Along a p u := by
  obtain ⟨r,h₁,h₂,rfl⟩ := h
  refine ⟨1-r,by linarith,by linarith,?_⟩
  ext <;> simp <;> ring

theorem rotate (p a b : V2) : turn p a b = turn a b p := by
  simp [turn,det]
  ring

theorem Fan.rotate (h : Fan p a b c) : Fan p b c a :=
  ⟨h.2.1, h.2.2, h.1⟩

theorem Fan.total (h : Fan p a b c) : 0 < turn a b c := by
  have e : turn a b c = turn p a b + turn p b c + turn p c a := by
    simp [turn,det]
    ring
  rw [e]
  exact add_pos (add_pos h.1 h.2.1) h.2.2

theorem Fan.inside (h : Fan p a b c) : OpenTriangle a b c p := by
  have pos := h.total
  refine ⟨turn p c a / turn a b c, turn p a b / turn a b c,
    div_pos h.2.2 pos, div_pos h.1 pos, ?_, ?_⟩
  · rw [← add_div, div_lt_one pos]
    have e : turn a b c = turn p a b + turn p b c + turn p c a := by
      simp [turn,det]
      ring
    linarith only [e,h.2.1]
  · have nz := pos.ne'
    apply Prod.ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul] <;> field_simp <;> simp [turn,det] <;> ring

theorem Fan.interior (h : Fan p a b c) :
    p ∈ _root_.interior (convexHull ℝ ({a,b,c} : Set V2)) := by
  exact h.inside.mem_interior (convex_convexHull _ _) (subset_convexHull _ _ (by simp))
    (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp)) h.total.ne'

theorem turn_along (h : 0 < turn p a b) (ha : Along p a u) :
    0 < turn p u b := by
  obtain ⟨r,h₁,_,rfl⟩ := ha
  have e : turn p (p+r • (a-p)) b = r * turn p a b := by
    simp [turn,det]
    ring
  rw [e]
  exact mul_pos h₁ h

theorem turn_second (h : 0 < turn p a b) (hb : Along p b v) :
    0 < turn p a v := by
  obtain ⟨r,h₁,_,rfl⟩ := hb
  have e : turn p a (p+r • (b-p)) = r * turn p a b := by
    simp [turn,det]
    ring
  rw [e]
  exact mul_pos h₁ h

theorem Fan.shorten (h : Fan p a b c) (ha : Along p a u) : Fan p u b c :=
  ⟨turn_along h.1 ha,h.2.1,turn_second h.2.2 ha⟩

theorem Fan.clip (h : Fan p a b c) (ha : Along p a u)
    (hb : Along p b v) (hc : Along p c w) : Fan p u v w :=
  (((h.shorten ha).rotate.shorten hb).rotate.shorten hc).rotate

theorem Fan.outward (h : Fan p a b c) (ha : Along p a u)
    (hb : Along p b v) (hc : Along p c w) : Fan u a v w := by
  refine ⟨?_,(h.clip ha hb hc).total,?_⟩
  · rw [Cell.rotate]
    apply turn_second _ ha.reverse
    rw [Cell.rotate,Cell.rotate]
    exact turn_second h.1 hb
  · rw [Cell.rotate,Cell.rotate]
    apply turn_along _ ha.reverse
    rw [Cell.rotate]
    exact turn_along h.2.2 hc

theorem five_cuts (base : Fan p a b c) (hu : Along p a u)
    (hv : Along p b v) (hw : Along p c w)
    (hx : Along w u x) (hy : Along w v y) (hz : Along w c z) :
    Fan p u v w ∧ Fan w x y z ∧ Fan u a v x ∧ Fan v b y u ∧
    Fan x u y z ∧ Fan y v z x ∧ Fan z c x y := by
  have first := base.outward hu hv hw
  have second := base.rotate.outward hv hw hu
  have third := base.rotate.rotate.outward hw hu hv
  have cut := third.rotate
  exact ⟨base.clip hu hv hw,cut.clip hx hy hz,
    (first.rotate.rotate.shorten hx.reverse).rotate,
    (second.rotate.shorten hy.reverse).rotate.rotate,
    cut.outward hx hy hz,cut.rotate.outward hy hz hx,third.outward hz hx hy⟩

variable {S : Set V2} {n m : V2} {ε : ℝ}

def Support (S : Set V2) (p n : V2) :=
  p ∈ S ∧ n ≠ 0 ∧ ∀ q ∈ S, dot2 n q ≤ dot2 n p

def Opposite (S : Set V2) (p q : V2) :=
  ∃ n, Support S p n ∧ Support S q (-n)

def Almost (S : Set V2) (p q : V2) (ε : ℝ) :=
  ∃ n m, Support S p n ∧ Support S q m ∧ dot2 n m < 0 ∧
    |det n m| ≤ ε * (-dot2 n m)

theorem Support.hull (h : Support S p n) : Support (convexHull ℝ S) p n := by
  refine ⟨subset_convexHull ℝ S h.1,h.2.1,?_⟩
  have conv : Convex ℝ {x : V2 | dot2 n x ≤ dot2 n p} := by
    intro a ha b hb r s hr hs rs
    change dot2 n a ≤ dot2 n p at ha
    change dot2 n b ≤ dot2 n p at hb
    change dot2 n (r • a + s • b) ≤ dot2 n p
    have e : dot2 n (r • a + s • b) = r * dot2 n a + s * dot2 n b := by
      simp [dot2]
      ring
    rw [e]
    calc
      _ ≤ r * dot2 n p + s * dot2 n p :=
        add_le_add (mul_le_mul_of_nonneg_left ha hr) (mul_le_mul_of_nonneg_left hb hs)
      _ = _ := by rw [← add_mul,rs,one_mul]
  exact fun _ hx => convexHull_min (fun q hq => h.2.2 q hq) conv hx

theorem Support.restrict {T : Set V2} (h : Support S p n) (sub : T ⊆ S) (hp : p ∈ T) :
    Support T p n :=
  ⟨hp,h.2.1, fun q hq => h.2.2 q (sub hq)⟩

theorem Support.slide (h : Support S p n) {q : V2} (hq : q ∈ S)
    (eq : dot2 n q = dot2 n p) : Support S q n :=
  ⟨hq,h.2.1,fun z hz => (h.2.2 z hz).trans_eq eq.symm⟩

theorem triangle_support (h : turn b c a ≠ 0) :
    ∃ n, Support ({a,b,c} : Set V2) a n ∧ Support ({a,b,c} : Set V2) b (-n) ∧
    dot2 n b = dot2 n c := by
  have aux : ∃ n, dot2 n b = dot2 n c ∧ dot2 n b < dot2 n a := by
    let k : V2 := (b.2-c.2,c.1-b.1)
    have d : dot2 k b = dot2 k c := by simp [k,dot2]; ring
    have eq : dot2 k a - dot2 k b = turn b c a := by simp [k,dot2,turn,det]; ring
    rcases lt_or_gt_of_ne h with lo|hi
    · refine ⟨-k,?_,?_⟩ <;> simp [dot2] at * <;> linarith
    · exact ⟨k,d,by linarith⟩
  obtain ⟨k,eq,lt⟩ := aux
  have nz : k ≠ 0 := by rintro rfl; simp [dot2] at lt
  refine ⟨k,⟨by simp,nz,?_⟩,⟨by simp,neg_ne_zero.mpr nz,?_⟩,eq⟩
  · intro z hz
    simp at hz
    rcases hz with rfl|rfl|rfl <;> linarith
  · intro z hz
    simp at hz
    rcases hz with rfl|rfl|rfl <;> simp [dot2] at * <;> linarith

theorem triangle_opposite (h : turn b c a ≠ 0) : Opposite ({a,b,c} : Set V2) a b := by
  obtain ⟨n,hi,lo,_⟩ := triangle_support h
  exact ⟨n,hi,lo⟩

theorem chopped_side (h : turn b c a ≠ 0) (sub : S ⊆ convexHull ℝ ({a,b,c} : Set V2))
    (ap : a ∈ S) (zp : z ∈ S) (hz : Along b c z) : Opposite S a z := by
  obtain ⟨n,hi,lo,eq⟩ := triangle_support h
  refine ⟨n,hi.hull.restrict sub ap,?_⟩
  have equal : dot2 (-n) z = dot2 (-n) b := by
    obtain ⟨t,_,_,rfl⟩ := hz
    simp [dot2] at *
    linear_combination t * eq
  exact (lo.hull.slide (sub zp) equal).restrict sub zp

def Narrow (S : Set V2) (ε : ℝ) :=
  ∀ a ∈ S, ∀ b ∈ S, |a.2-b.2| ≤ ε*|a.1-b.1|

def Extreme (S : Set V2) (p : V2) :=
  p ∈ S ∧ ((∀ q ∈ S, q.1 ≤ p.1) ∨ (∀ q ∈ S, p.1 ≤ q.1))

def Tilt (n : V2) (ε : ℝ) := |n.1| ≤ ε*|n.2|

def Edge (S : Set V2) (p q n : V2) :=
  Support S p n ∧ q ∈ S ∧ p.1 ≠ q.1 ∧ dot2 n p = dot2 n q

theorem Edge.slope (h : Edge S a b n) (rise : |a.2-b.2| ≤ ε*|a.1-b.1|) :
    Tilt n ε ∧ n.2 ≠ 0 := by
  obtain ⟨hn,_,ne,eq⟩ := h
  have nz : 0 < |a.1-b.1| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have e : n.1*(a.1-b.1) = n.2*(b.2-a.2) := by
    unfold dot2 at eq
    linarith
  have tilt : Tilt n ε := by
    apply le_of_mul_le_mul_right _ nz
    calc
      |n.1| * |a.1-b.1| = |n.2| * |a.2-b.2| := by
        rw [← abs_mul,e,abs_mul,abs_sub_comm b.2]
      _ ≤ |n.2| * (ε*|a.1-b.1|) := mul_le_mul_of_nonneg_left rise (abs_nonneg _)
      _ = ε*|n.2| * |a.1-b.1| := by ring
  refine ⟨tilt,?_⟩
  intro hzero
  have h₁ : n.1 = 0 := by simpa [Tilt,hzero] using tilt
  exact hn.2.1 (Prod.ext h₁ hzero)

theorem tilt_estimate (e : ε ≤ 1/2) (en : 0 ≤ ε) (hn : Tilt n ε) (hm : Tilt m ε)
    (sign : n.2*m.2 < 0) : dot2 n m < 0 ∧ |det n m| ≤ (3*ε)*(-dot2 n m) := by
  let D := |n.2| * |m.2|
  have pos : 0 < D := by unfold D; rw [← abs_mul,abs_of_neg sign]; linarith
  have sum : dot2 n m = n.1*m.1-D := by
    unfold D dot2
    rw [← abs_mul,abs_of_neg sign]
    ring
  have first : n.1*m.1 ≤ D/4 := by
    have half (x : V2) (t : Tilt x ε) : |x.1| ≤ 1/2 * |x.2| :=
      t.trans (mul_le_mul_of_nonneg_right e (abs_nonneg _))
    apply (le_abs_self _).trans
    rw [abs_mul]
    calc
      _ ≤ (1/2 * |n.2|) * (1/2 * |m.2|) :=
        mul_le_mul (half n hn) (half m hm) (abs_nonneg _) (by positivity)
      _ = D/4 := by unfold D; ring
  have second : |det n m| ≤ 2*ε*D := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (ε*|n.2|)*|m.2| + |n.2| * (ε*|m.2|) :=
        add_le_add (mul_le_mul_of_nonneg_right hn (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
      _ = 2*ε*D := by unfold D; ring
  refine ⟨by linarith,second.trans ?_⟩
  rw [mul_comm 2 ε,mul_assoc,mul_comm 3 ε,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) en

theorem Extreme.choose (h : Extreme S p) (hs : Narrow S ε) {v : ℝ} (nz : v ≠ 0)
    (en : 0 ≤ ε) : ∃ n : V2, Support S p n ∧ Tilt n ε ∧ n.2 = v := by
  have bound (q : V2) (hq : q ∈ S) : v*(q.2-p.2) ≤ ε*|v| * |q.1-p.1| := by
    apply (le_abs_self _).trans
    rw [abs_mul, mul_comm ε, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs q hq p h.1) (abs_nonneg _)
  rcases h with ⟨hp,e|e⟩
  · refine ⟨(ε*|v|,v),⟨hp,fun k => nz (congrArg Prod.snd k),?_⟩,?_,rfl⟩
    · intro q hq
      have k := bound q hq
      rw [abs_of_nonpos (sub_nonpos.mpr (e q hq))] at k
      simp only [dot2]; linarith
    · exact (abs_of_nonneg (mul_nonneg en (abs_nonneg v))).le
  · refine ⟨(-(ε*|v|),v),⟨hp,fun k => nz (congrArg Prod.snd k),?_⟩,?_,rfl⟩
    · intro q hq
      have k := bound q hq
      rw [abs_of_nonneg (sub_nonneg.mpr (e q hq))] at k
      simp only [dot2]; linarith
    · simp [Tilt,abs_of_nonneg en]

theorem upper_supports (h : Extreme S p) (hs : Narrow S ε) (edge : Edge S a b n)
    (en : 0 ≤ ε) (e : ε ≤ 1/2) : Almost S p a (3*ε) := by
  have ⟨t,nz⟩ := edge.slope (hs a edge.1.1 b edge.2.1)
  obtain ⟨m,hm,tm,ey⟩ := h.choose hs (neg_ne_zero.mpr nz) en
  have sign : m.2 * n.2 < 0 := by rw [ey]; nlinarith [_root_.sq_pos_of_ne_zero nz]
  exact ⟨m,n,hm,edge.1,tilt_estimate e en tm t sign⟩

theorem shallow_supports (h : Edge S p a n) (g : Edge S u b m)
    (hn : |p.2-a.2| ≤ ε*|p.1-a.1|) (hm : |u.2-b.2| ≤ ε*|u.1-b.1|)
    (sign : n.2*m.2 < 0) (en : 0 ≤ ε) (e : ε ≤ 1/2) :
    Almost S p u (3*ε) :=
  ⟨n,m,h.1,g.1,tilt_estimate e en (h.slope hn).1 (g.slope hm).1 sign⟩

theorem Along.bounds (h : Along p a u) :
    min p.1 a.1 ≤ u.1 ∧ u.1 ≤ max p.1 a.1 := by
  obtain ⟨r,pr,rs,rfl⟩ := h
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]
  rcases le_total p.1 a.1 with h|h
  · rw [min_eq_left h,max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h,max_eq_left h]
    constructor <;> nlinarith

theorem middle_extreme (hx : Along w u x) (hy : Along w v y) :
    Extreme {u,v,y,x} u ∨ Extreme {u,v,y,x} v := by
  rcases le_total u.1 v.1 with a|a
  · rcases le_total u.1 w.1 with b|b
    · left
      refine ⟨by simp,.inr ?_⟩
      intro z hz
      have lx := (le_min b le_rfl).trans hx.bounds.1
      have ly := (le_min b a).trans hy.bounds.1
      simp at hz
      rcases hz with rfl|rfl|rfl|rfl <;> first | exact le_rfl | assumption
    · right
      refine ⟨by simp,.inl ?_⟩
      intro z hz
      have ux := hx.bounds.2.trans (max_le (b.trans a) a)
      have uy := hy.bounds.2.trans (max_le (b.trans a) le_rfl)
      simp at hz
      rcases hz with rfl|rfl|rfl|rfl <;> first | exact le_rfl | assumption
  · rcases le_total v.1 w.1 with b|b
    · right
      refine ⟨by simp,.inr ?_⟩
      intro z hz
      have lx := (le_min b a).trans hx.bounds.1
      have ly := (le_min b le_rfl).trans hy.bounds.1
      simp at hz
      rcases hz with rfl|rfl|rfl|rfl <;> first | exact le_rfl | assumption
    · left
      refine ⟨by simp,.inl ?_⟩
      intro z hz
      have ux := hx.bounds.2.trans (max_le (b.trans a) le_rfl)
      have uy := hy.bounds.2.trans (max_le (b.trans a) a)
      simp at hz
      rcases hz with rfl|rfl|rfl|rfl <;> first | exact le_rfl | assumption

theorem top_extreme (hu : Along p a u) (hv : Along p b v)
    (ext : Extreme {a,b,p} a) : Extreme {a,b,v,u} a := by
  refine ⟨by simp,?_⟩
  rcases ext.2 with he|he
  · left
    have z := he p (by simp)
    have s := he b (by simp)
    have t := hu.bounds.2.trans (max_le z le_rfl)
    have l := hv.bounds.2.trans (max_le z s)
    intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl <;> first | exact le_rfl | assumption
  · right
    have z := he p (by simp)
    have s := he b (by simp)
    have t := (le_min z le_rfl).trans hu.bounds.1
    have l := (le_min z s).trans hv.bounds.1
    intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl <;> first | exact le_rfl | assumption

def Corner (S : Set V2) (p a b : V2) :=
  a ∈ S ∧ b ∈ S ∧
  ∀ z ∈ S, z ≠ p → ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 1 ≤ s+t ∧
    z = p + s • (a-p) + t • (b-p)

def Cut (S : Set V2) (p u v : V2) := insert u (insert v (S \ {p}))

theorem Along.score (h : Along p a u) (n : V2) (ha : dot2 n a ≤ dot2 n p) :
    dot2 n a ≤ dot2 n u ∧ dot2 n u ≤ dot2 n p := by
  obtain ⟨r,pr,rs,rfl⟩ := h
  have e : dot2 n (p + r • (a-p)) = dot2 n p + r * (dot2 n a - dot2 n p) := by
    simp [dot2]
    ring
  rw [e]
  constructor <;> nlinarith

theorem Corner.after_clip (h : Corner S p a b) (ha : Along p a u) (hb : Along p b v)
    (supp : Support S p n) : ∃ q ∈ ({u,v} : Set V2), Support (Cut S p u v) q n := by
  obtain ⟨la,ua⟩ := ha.score n (supp.2.2 a h.1)
  obtain ⟨lb,ub⟩ := hb.score n (supp.2.2 b h.2.1)
  have maxCut : ∃ q ∈ ({u,v} : Set V2), dot2 n u ≤ dot2 n q ∧ dot2 n v ≤ dot2 n q ∧
      dot2 n q ≤ dot2 n p := by
    rcases le_total (dot2 n u) (dot2 n v) with k|k
    · exact ⟨v,by simp,k,le_rfl,ub⟩
    · exact ⟨u,by simp,le_rfl,k,ua⟩
  obtain ⟨q,qm,h₁,h₂,h₃⟩ := maxCut
  refine ⟨q,qm,?_,supp.2.1,?_⟩
  · simp [Cut] at *
    exact qm.imp_right Or.inl
  intro w hw
  simp only [Cut, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|⟨ws,wp⟩
  · exact h₁
  · exact h₂
  obtain ⟨s,t,ps,pt,add,rfl⟩ := h.2.2 w ws wp
  have z : dot2 n (p + s • (a-p) + t • (b-p)) =
      dot2 n p + s * (dot2 n a-dot2 n p) + t * (dot2 n b-dot2 n p) := by
    simp [dot2]
    ring
  rw [z]
  have upper := mul_nonneg (sub_nonneg.mpr add) (sub_nonneg.mpr h₃)
  linarith only [upper,mul_le_mul_of_nonneg_left (la.trans h₁) ps,
    mul_le_mul_of_nonneg_left (lb.trans h₂) pt]

def Exposed (S : Set V2) :=
  ∀ z ∈ S, ∃ n, Support S z n ∧ ∀ r ∈ S, r ≠ z → dot2 n r < dot2 n z

theorem corner_of_sector (ex : Exposed S) (hp : p ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (positive : 0 < turn p a b)
    (sector : ∀ z ∈ S, 0 ≤ turn p a z ∧ 0 ≤ turn p z b) :
    Corner S p a b := by
  refine ⟨ha,hb,?_⟩
  intro q hq ne
  let s := turn p q b / turn p a b
  let t := turn p a q / turn p a b
  have ps : 0 ≤ s := div_nonneg (sector q hq).2 positive.le
  have pt : 0 ≤ t := div_nonneg (sector q hq).1 positive.le
  have eq : q = p + s • (a-p) + t • (b-p) := by
    have nz := positive.ne'
    unfold s t
    apply Prod.ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul] <;> field_simp <;> simp [turn,det] <;> ring
  refine ⟨s,t,ps,pt,?_,eq⟩
  obtain ⟨k,hk,strict⟩ := ex q hq
  have score : dot2 k q =
      dot2 k p + s * (dot2 k a-dot2 k p) + t * (dot2 k b-dot2 k p) := by
    conv => lhs; rw [eq]
    simp [dot2]
    ring
  by_contra! small
  have upper := mul_pos (sub_pos.mpr small) (sub_pos.mpr (strict p hp ne.symm))
  linarith only [score, upper, mul_le_mul_of_nonneg_left (hk.2.2 a ha) ps,
    mul_le_mul_of_nonneg_left (hk.2.2 b hb) pt]

theorem Corner.chord (h : Corner S p a b) (ha : Along p a u) (hb : Along p b v)
    (pos : 0 < turn p a b) :
    0 < turn u v p ∧ ∀ q ∈ S, q ≠ p → turn u v q < 0 := by
  refine ⟨?_,?_⟩
  · rw [← rotate]
    exact turn_second (turn_along pos ha) hb
  intro q hq ne
  obtain ⟨s,t,ps,pt,large,rfl⟩ := h.2.2 q hq ne
  obtain ⟨r,pr,hr,rfl⟩ := ha
  obtain ⟨k,pk,hk,rfl⟩ := hb
  have e : turn (p+r • (a-p)) (p+k • (b-p)) (p+s • (a-p)+t • (b-p)) =
      (r*k - s*k - t*r)*turn p a b := by
    simp [turn,det]
    ring
  rw [e]
  apply mul_neg_of_neg_of_pos _ pos
  have sub : 0 ≤ r*k*((s+t)-1) := mul_nonneg (mul_nonneg pr.le pk.le) (sub_nonneg.mpr large)
  rcases ps.eq_or_lt with eq|lt
  · have lt : 0 < t := by linarith
    have up := mul_pos (mul_pos pr lt) (sub_pos.mpr hk)
    rw [← eq] at sub ⊢
    linarith only [up,sub]
  · have up := mul_pos (mul_pos pk lt) (sub_pos.mpr hr)
    have more := mul_nonneg (mul_nonneg pr.le pt) (sub_nonneg.mpr hk.le)
    linarith only [up,more,sub]

theorem Corner.exposed_cut (h : Corner S p a b) (ha : Along p a u) (hb : Along p b v)
    (pos : 0 < turn p a b) :
    ∃ n, Support (Cut S p u v) u n ∧ Support (Cut S p u v) v n ∧
      dot2 n u < dot2 n p ∧ ∀ q ∈ S, q ≠ p → dot2 n q < dot2 n u := by
  let n : V2 := (u.2-v.2,v.1-u.1)
  have line (q : V2) : dot2 n q - dot2 n u = turn u v q := by simp [n,dot2,turn,det]; ring
  obtain ⟨outside,inside⟩ := h.chord ha hb pos
  have far : dot2 n u < dot2 n p := by linarith only [line p,outside]
  have strict (q : V2) (hq : q ∈ S) (ne : q ≠ p) : dot2 n q < dot2 n u := by
    linarith only [line q,inside q hq ne]
  have nz : n ≠ 0 := by intro eq; rw [eq] at far; simp [dot2] at far
  have tie : dot2 n v = dot2 n u := by simp [dot2,n]; ring
  have sup : Support (Cut S p u v) u n := by
    refine ⟨by simp [Cut],nz,?_⟩
    intro q hq
    simp only [Cut,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff] at hq
    rcases hq with rfl|rfl|⟨mem,ne⟩
    · exact le_rfl
    · exact tie.le
    · exact (strict _ mem ne).le
  exact ⟨n,sup,sup.slide (by simp [Cut]) tie,far,strict⟩

end VertexDecision.Cell
