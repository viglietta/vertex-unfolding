import Flare.Unfolding
import Flare.Packing
import Mathlib.Analysis.Convex.Topology

noncomputable section

namespace VertexDecision
open Flare

structure PanelMarker (B θ : ℝ) (p u : V2) (S : Set V2) : Prop where
  unit : sq2 u = 1
  contains : ∀ (x : V2) (r : ℝ), 0 ≤ r → θ*r < 100*B →
    sq2 (x-p) ≤ r^2 → θ*r < 2*dot2 u (x-p) → x ∈ S

def ExceedsWidth (K : Set V2) (w : ℝ) : Prop :=
  ∀ u : V2, sq2 u = 1 → ∃ x ∈ K, ∃ y ∈ K, w < dot2 u (x-y)

namespace PanelMarker

variable {B θ d : ℝ} {p q u v : V2} {S T K : Set V2}

private theorem dot_add (a b c : V2) :
    dot2 a (b+c) = dot2 a b + dot2 a c := by
  simp only [dot2, Prod.fst_add, Prod.snd_add]
  ring

private theorem dot_smul (a b : V2) (r : ℝ) :
    dot2 a (r • b) = r * dot2 a b := by
  simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem sq_smul (r : ℝ) (a : V2) :
    sq2 (r • a) = r^2 * sq2 a := by
  simp only [sq2, dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem sq_add_le (a b : V2) :
    sq2 (a+b) ≤ 2 * (sq2 a + sq2 b) := by
  have h : sq2 (a+b) + sq2 (a-b) = 2 * (sq2 a + sq2 b) := by
    simp only [sq2, dot2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  linarith only [h, Plane.sq_nonneg (a-b)]

private theorem dot_bound {a b : V2} {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : sq2 a ≤ r^2) (hb : sq2 b ≤ s^2) :
    |dot2 a b| ≤ r*s := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hr hs)).mp
  rw [mul_pow, sq_abs]
  have h := mul_le_mul ha hb (Plane.sq_nonneg _) (sq_nonneg _)
  linarith only [Plane.gram a b, sq_nonneg (Plane.det a b), h]

private theorem dot_unit {a b : V2} {r : ℝ}
    (ha : sq2 a = 1) (hr : 0 ≤ r) (hb : sq2 b ≤ r^2) :
    |dot2 a b| ≤ r := by
  simpa using dot_bound (a := a) (b := b) (r := 1) zero_le_one hr (by rw [ha]; norm_num) hb

private theorem common_direction (hu : sq2 u = 1) (hv : sq2 v = 1)
    (ht : 0 < θ) (h : (2*θ)^2 < sq2 (u+v)) :
    ∃ w : V2, sq2 w = 1 ∧ θ < dot2 u w ∧ θ < dot2 v w := by
  let l := Real.sqrt (sq2 (u+v))
  have hl : l^2 = sq2 (u+v) := Real.sq_sqrt (Plane.sq_nonneg _)
  have big : 2*θ < l :=
    (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by rw [hl]; exact h)
  have pos : 0 < l := lt_trans (by positivity) big
  have h₁ : 2*dot2 u (u+v) = l^2 := by
    rw [hl]
    simp only [dot2, sq2, Prod.fst_add, Prod.snd_add] at hu hv ⊢
    linarith only [hu, hv]
  have h₂ : 2*dot2 v (u+v) = l^2 := by
    rw [hl]
    simp only [dot2, sq2, Prod.fst_add, Prod.snd_add] at hu hv ⊢
    linarith only [hu, hv]
  refine ⟨l⁻¹ • (u+v), ?_, ?_, ?_⟩
  · rw [sq_smul, ← hl, inv_pow, inv_mul_cancel₀ (by positivity)]
  · rw [dot_smul, inv_mul_eq_div, lt_div_iff₀ pos]
    linarith only [h₁, mul_lt_mul_of_pos_right big pos]
  · rw [dot_smul, inv_mul_eq_div, lt_div_iff₀ pos]
    linarith only [h₂, mul_lt_mul_of_pos_right big pos]

theorem opposite (m : PanelMarker B θ p u S) (n : PanelMarker B θ q v T)
    (hB : 0 < B) (ht : 0 < θ) (small : θ ≤ 1/10)
    (near : sq2 (p-q) ≤ B^2) (apart : Disjoint S T) :
    sq2 (u+v) ≤ (2*θ)^2 := by
  by_contra! violation
  obtain ⟨w, hw, hu, hv⟩ := common_direction m.unit n.unit ht violation
  let r := 20*B/θ
  have rp : 0 < r := div_pos (by positivity) ht
  have er : θ*r = 20*B := mul_div_cancel₀ _ ht.ne'
  have br : 4*B ≤ r := by
    linarith only [hB, er, mul_le_mul_of_nonneg_right small rp.le]
  let x := p + r • w
  have xp : x - p = r • w := add_sub_cancel_left p _
  have xq : x - q = r • w + (p-q) := by
    unfold x
    rw [add_comm, add_sub_assoc]
  have len : sq2 (r • w) = r^2 := by rw [sq_smul, hw, mul_one]
  have xs : x ∈ S := by
    apply m.contains x r rp.le (by linarith only [hB,er])
    · rw [xp, len]
    · rw [xp, dot_smul]
      linarith only [mul_lt_mul_of_pos_left hu rp, er, hB]
  have xt : x ∈ T := by
    apply n.contains x (3*r/2) (by positivity) (by linarith only [hB,er])
    · rw [xq]
      have h := (sq_le_sq₀ (by positivity) rp.le).mpr br
      linarith only [near, len, h, sq_add_le (r • w) (p-q), sq_nonneg B]
    · rw [xq, dot_add, dot_smul]
      have loss := (abs_le.mp (dot_unit n.unit hB.le near)).1
      linarith only [mul_lt_mul_of_pos_left hv rp, er, hB, loss]
  exact Set.disjoint_left.mp apart xs xt

theorem no_three {r w : V2} {U : Set V2}
    (m : PanelMarker B θ p u S) (n : PanelMarker B θ q v T)
    (k : PanelMarker B θ r w U) (hB : 0 < B) (ht : 0 < θ)
    (small : θ ≤ 1/10) (pq : sq2 (p-q) ≤ B^2) (pr : sq2 (p-r) ≤ B^2)
    (qr : sq2 (q-r) ≤ B^2) (st : Disjoint S T) (su : Disjoint S U)
    (tu : Disjoint T U) : False := by
  have id : sq2 (u+v) + sq2 (u+w) + sq2 (v+w) =
      sq2 u + sq2 v + sq2 w + sq2 (u+v+w) := by
    simp only [sq2, dot2, Prod.fst_add, Prod.snd_add]
    ring
  have h := (sq_le_sq₀ ht.le (by norm_num)).mpr small
  linarith only [id, m.unit, n.unit, k.unit, Plane.sq_nonneg (u+v+w), h,
    m.opposite n hB ht small pq st, m.opposite k hB ht small pr su,
    n.opposite k hB ht small qr tu]

theorem strip (m : PanelMarker B θ p u S) (n : PanelMarker B θ q v T)
    (hB : 0 < B) (ht : 0 < θ) (small : θ ≤ 1/10)
    (near : sq2 (p-q) ≤ B^2) (apart : Disjoint S T)
    (hd : 0 ≤ d) (span : sq2 (p-q) ≤ d^2)
    (left : ∀ x ∈ K, sq2 (x-p) ≤ B^2) (right : ∀ x ∈ K, sq2 (x-q) ≤ B^2)
    (ks : Disjoint K S) (kt : Disjoint K T) :
    ∀ x ∈ K, ∀ y ∈ K, dot2 u (x-y) ≤ d + 3*θ*B := by
  intro x hx y hy
  have h₁ : 2*dot2 u (x-p) ≤ θ*B := by
    by_contra! h
    exact Set.disjoint_left.mp ks hx
      (m.contains x B hB.le (by linarith only [hB, mul_le_mul_of_nonneg_right small hB.le])
        (left x hx) h)
  have h₂ : 2*dot2 v (y-q) ≤ θ*B := by
    by_contra! h
    exact Set.disjoint_left.mp kt hy
      (n.contains y B hB.le (by linarith only [hB, mul_le_mul_of_nonneg_right small hB.le])
        (right y hy) h)
  have h₃ := (abs_le.mp (dot_bound (by positivity : 0 ≤ 2*θ) hB.le
    (m.opposite n hB ht small near apart) (right y hy))).1
  have h₄ := (abs_le.mp (dot_unit m.unit hd span)).2
  have id : dot2 u (x-y) = dot2 u (x-p) + dot2 u (p-q) + dot2 v (y-q) -
      dot2 (u+v) (y-q) := by
    simp only [dot2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  linarith only [h₁, h₂, h₃, h₄, id]

theorem width_exclusion (m : PanelMarker B θ p u S) (n : PanelMarker B θ q v T)
    (hB : 0 < B) (ht : 0 < θ) (small : θ ≤ 1/10)
    (near : sq2 (p-q) ≤ B^2) (apart : Disjoint S T)
    (hd : 0 ≤ d) (span : sq2 (p-q) ≤ d^2)
    (left : ∀ x ∈ K, sq2 (x-p) ≤ B^2) (right : ∀ x ∈ K, sq2 (x-q) ≤ B^2)
    (ks : Disjoint K S) (kt : Disjoint K T) (wide : ExceedsWidth K (d + 3*θ*B)) :
    False := by
  obtain ⟨x,hx,y,hy,h⟩ := wide u m.unit
  exact h.not_ge (m.strip n hB ht small near apart hd span left right ks kt x hx y hy)

end PanelMarker

structure PanelMetric (B θ s l r : ℝ) : Prop where
  edge : 0 < s
  first : 0 < s + l - r
  second : 0 < s + r - l
  altitude : (100*B)^2 * s ≤ θ^2 * (s*l-((s+l-r)/2)^2)
  left : 4*(s*l-((s+l-r)/2)^2) ≤ (θ*((s+l-r)/2))^2
  right : 4*(s*l-((s+l-r)/2)^2) ≤ (θ*((s+r-l)/2))^2

namespace PanelMarker

private theorem dot_sub (a b c : V2) :
    dot2 a (b-c) = dot2 a b - dot2 a c := by
  simp only [dot2, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem dot_flip (a b : V2) : dot2 a b = dot2 b a := by
  unfold dot2
  ring

private theorem dot_sub_first (a b c : V2) :
    dot2 (a-b) c = dot2 a c - dot2 b c := by
  simp only [dot2, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem coordinates {n e y z : V2}
    (hn : sq2 n = 1) (he : 0 < sq2 e) (hne : dot2 n e = 0)
    (h₁ : dot2 n y = dot2 n z) (h₂ : dot2 e y = dot2 e z) : y = z := by
  have hd : Plane.det n e ≠ 0 := by
    have h := Plane.gram n e
    rw [hn, hne] at h
    intro h'
    rw [h'] at h
    linarith
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    unfold Plane.det dot2 at *
    linear_combination e.2 * h₁ - n.2 * h₂
  · apply mul_left_cancel₀ hd
    unfold Plane.det dot2 at *
    linear_combination n.1 * h₂ - e.1 * h₁

private theorem get_normal {e a : V2}
    (he : 0 < sq2 e) (hg : 0 < sq2 e * sq2 a - dot2 e a ^ 2) :
    ∃ n : V2, sq2 n = 1 ∧ dot2 n e = 0 ∧ 0 < dot2 n a ∧
      sq2 e * dot2 n a ^ 2 = sq2 e * sq2 a - dot2 e a ^ 2 := by
  let N := (sq2 e) • a - (dot2 e a) • e
  let G := sq2 e * sq2 a - dot2 e a ^ 2
  have ee : dot2 e e = sq2 e := rfl
  have aa : dot2 a a = sq2 a := rfl
  have d₁ : dot2 e N = 0 := by
    unfold N
    rw [dot_sub, dot_smul, dot_smul, ee]
    ring
  have d₂ : dot2 a N = G := by
    unfold N G
    rw [dot_sub, dot_smul, dot_smul, aa, dot_flip a e]
    ring
  have d₃ : sq2 N = sq2 e * G := by
    change dot2 N ((sq2 e) • a - (dot2 e a) • e) = _
    rw [dot_sub, dot_smul, dot_smul, dot_flip N a, dot_flip N e, d₁, d₂]
    ring
  have pos : 0 < sq2 N := d₃.symm ▸ mul_pos he hg
  let k := (Real.sqrt (sq2 N))⁻¹
  have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr pos)
  have unit : sq2 (k • N) = 1 := by
    unfold k
    rw [sq_smul, inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  refine ⟨k • N, unit, ?_, ?_, ?_⟩
  · rw [dot_flip, dot_smul, d₁, mul_zero]
  · rw [dot_flip, dot_smul, d₂]
    exact mul_pos hk hg
  · rw [dot_flip, dot_smul, d₂]
    rw [sq_smul, d₃] at unit
    exact (show sq2 e * (k * G)^2 = G by linear_combination G * unit)

private theorem in_triangle {n p a b x : V2} {s l r t : ℝ}
    (sp : 0 < s) (se : sq2 (b-a) = s) (sum : l+r = s)
    (hn : sq2 n = 1) (h₀ : dot2 n (b-a) = 0)
    (h₁ : dot2 (b-a) (a-p) = -l) (h₂ : dot2 (b-a) (b-p) = r)
    (hnx : dot2 n (x-p) = t*dot2 n (a-p))
    (left : -(t*l) < dot2 (b-a) (x-p)) (right : dot2 (b-a) (x-p) < t*r)
    (top : t < 1) : OpenTriangle p a b x := by
  let m := dot2 (b-a) (x-p)
  let ca := (t*r - m)/s
  let cb := (t*l + m)/s
  have eq : ca+cb = t := by
    unfold ca cb
    rw [← add_div, div_eq_iff sp.ne']
    linear_combination t * sum
  have par : dot2 n (b-p) = dot2 n (a-p) := by
    rw [dot_sub] at h₀
    rw [dot_sub, dot_sub]
    linarith only [h₀]
  have hp : x - p = ca • (a-p) + cb • (b-p) := by
    apply coordinates hn (se.symm ▸ sp) h₀
    · rw [dot_add, dot_smul, dot_smul, par, hnx, ← add_mul, eq]
    · rw [dot_add, dot_smul, dot_smul, h₁, h₂]
      change m = _
      unfold ca cb
      field_simp
      linear_combination -m * sum
  refine ⟨ca,cb,div_pos (sub_pos.mpr right) sp,
    div_pos (by change 0 < t*l + dot2 (b-a) (x-p); linarith only [left]) sp,
    eq.trans_lt top,?_⟩
  rw [add_assoc, ← hp, add_sub_cancel]

private theorem lateral_bound {k h r t θ l : ℝ}
    (hk : 0 < k) (hh : 0 < h) (ht : 0 < θ) (tp : 0 < t)
    (lpos : 0 < l) (angle : 4*(k^2*h^2) ≤ (θ*l)^2)
    (hx : θ*r < 2*(t*h)) :
    k*r < t*l := by
  have bound : 2*k*h ≤ θ*l := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [angle]
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [mul_lt_mul_of_pos_left hx hk, mul_le_mul_of_nonneg_left bound tp.le]

theorem from_metric {p a b : V2} {B θ : ℝ}
    (hB : 0 < B) (ht : 0 < θ)
    (m : PanelMetric B θ (sq2 (b-a)) (sq2 (a-p)) (sq2 (b-p))) :
    ∃ n, PanelMarker B θ p n {x | OpenTriangle p a b x} := by
  let e := b-a
  let l := (sq2 e + sq2 (a-p) - sq2 (b-p))/2
  let r := (sq2 e + sq2 (b-p) - sq2 (a-p))/2
  have he : 0 < sq2 e := m.edge
  have lp : 0 < l := half_pos m.first
  have rp : 0 < r := half_pos m.second
  have le : dot2 e (a-p) = -l := by
    simp only [l, e, sq2, dot2, Prod.fst_sub, Prod.snd_sub]
    ring
  have re : dot2 e (b-p) = r := by
    simp only [r, e, sq2, dot2, Prod.fst_sub, Prod.snd_sub]
    ring
  have sum : l + r = sq2 e := by unfold l r; ring
  have pos : 0 < sq2 e * sq2 (a-p) - dot2 e (a-p)^2 := by
    rw [le, neg_sq]
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) m.altitude) (sq_nonneg θ)
  obtain ⟨n, unit, perp, nh, gram⟩ := get_normal he pos
  rw [le, neg_sq] at gram
  let h := dot2 n (a-p)
  let k := Real.sqrt (sq2 e)
  have hk : 0 < k := Real.sqrt_pos.mpr he
  have ksq : k^2 = sq2 e := Real.sq_sqrt he.le
  have alt : 100*B ≤ θ*h := by
    apply (sq_le_sq₀ (by positivity) (mul_pos ht nh).le).mp
    apply le_of_mul_le_mul_left _ he
    rw [mul_pow θ, mul_left_comm (sq2 e), show sq2 e * h^2 = _ from gram, mul_comm (sq2 e)]
    exact m.altitude
  have dl : 4*(k^2*h^2) ≤ (θ*l)^2 := by rw [ksq, gram]; exact m.left
  have dr : 4*(k^2*h^2) ≤ (θ*r)^2 := by rw [ksq, gram]; exact m.right
  refine ⟨n,unit,?_⟩
  intro x z hz small dist front
  let t := dot2 n (x-p) / h
  have tp : 0 < t := div_pos (by linarith only [front, mul_nonneg ht.le hz]) nh
  have eq : dot2 n (x-p) = t*h := (div_mul_cancel₀ _ nh.ne').symm
  have top : t < 1 := by
    apply (div_lt_one nh).mpr
    exact lt_of_le_of_lt (abs_le.mp (dot_unit unit hz dist)).2
      (lt_of_mul_lt_mul_left (small.trans_le alt) ht.le)
  have projected := abs_le.mp (dot_bound hk.le hz (le_of_eq ksq.symm) dist)
  rw [eq] at front
  have lo := lateral_bound hk nh ht tp lp dl front
  have hi := lateral_bound hk nh ht tp rp dr front
  exact in_triangle he rfl sum unit perp le re eq
    ((neg_lt_neg lo).trans_le projected.1) (projected.2.trans_lt hi) top

theorem of_development {F : Type} {face : F → V3 → Prop} (D : Development face)
    {f : F} {p a b : V3} {B θ : ℝ} (hB : 0 < B) (ht : 0 < θ)
    (hp : face f p) (ha : face f a) (hb : face f b)
    (metrics : PanelMetric B θ (sq3 (b-a)) (sq3 (a-p)) (sq3 (b-p))) :
    ∃ n, PanelMarker B θ (D.place f p) n (interior (polygon (face f) (D.place f))) := by
  let P := D.place f p
  let A := D.place f a
  let C := D.place f b
  have m : PanelMetric B θ (sq2 (C-A)) (sq2 (A-P)) (sq2 (C-P)) := by
    unfold P A C
    rw [D.rigid _ _ _ hb ha, D.rigid _ _ _ ha hp, D.rigid _ _ _ hb hp]
    exact metrics
  obtain ⟨n,u,g⟩ := from_metric hB ht m
  have area : 0 < sq2 (C-A) * sq2 (A-P) - ((sq2 (C-A)+sq2 (A-P)-sq2 (C-P))/2)^2 := by
    have side := m.edge
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) m.altitude) (sq_nonneg θ)
  have eq : sq2 (A-P)*sq2 (C-P) - dot2 (A-P) (C-P)^2 =
      sq2 (C-A) * sq2 (A-P) - ((sq2 (C-A)+sq2 (A-P)-sq2 (C-P))/2)^2 := by
    simp only [sq2, dot2, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [← eq] at area
  refine ⟨n,u,?_⟩
  intro x r hr hs dist front
  exact inside_interior (s := face f) (g := D.place f)
    ⟨p,a,b,hp,ha,hb,sub_pos.mp area,g x r hr hs dist front⟩

end PanelMarker
end VertexDecision
