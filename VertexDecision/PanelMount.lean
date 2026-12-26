import VertexDecision.Branches
import VertexDecision.Metric
import VertexDecision.Cell

noncomputable section
namespace VertexDecision.Branches
open Flare

variable {θ L ε : ℝ} {A C P : V3}

theorem long_arms {a c : V3} (arms : Arms θ L a c)
    (tp : 0 < θ) (small : θ ≤ 1/10) (lp : 0 < L) :
    LongEdge (c-a) := by
  have ax : 0 < -a.1 := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) arms.left) tp.le
  have cx : 0 < c.1 := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) arms.right) tp.le
  have x : 800*L ≤ c.1-a.1 := by
    linarith only [arms.left,arms.right,mul_le_mul_of_nonneg_right small ax.le,
      mul_le_mul_of_nonneg_right small cx.le]
  have xp : 0 < c.1-a.1 := by linarith only [ax,cx]
  constructor
  · exact abs_pos.mpr xp.ne'
  · change 100*|c.2.1-a.2.1| ≤ |c.1-a.1|
    rw [abs_of_pos xp]
    linarith only [x,lp,arms.transverse.1,arms.transverse.2,abs_sub c.2.1 a.2.1]
  · change 100*|c.2.2-a.2.2| ≤ |c.1-a.1|
    rw [abs_of_pos xp]
    have bound : |c.2.2-a.2.2| ≤ L :=
      abs_le.mpr ⟨by linarith only [arms.high.1,arms.low.2],
        by linarith only [arms.high.2,arms.low.1]⟩
    linarith only [x,bound,lp]

theorem arm_height {a c : V3} (arms : Arms θ L a c)
    (tp : 0 < θ) (small : θ ≤ 1/10) (lp : 0 < L) :
    (L/2)^2*sq3 (c-a) < sq3 (c-a)*sq3 a - ((sq3 (c-a)+sq3 a-sq3 c)/2)^2 := by
  have edge := long_arms arms tp small lp
  have ax : 0 < -a.1 := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) arms.left) tp.le
  have cx : 0 < c.1 := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) arms.right) tp.le
  have x : 0 < c.1-a.1 := by linarith only [ax,cx]
  have up : sq3 (c-a) ≤ 2*(c.1-a.1)^2 := by
    have sy := sq_le_sq₀ (show 0 ≤ 100*|(c-a).2.1| by positivity) edge.nonzero.le
    have sz := sq_le_sq₀ (show 0 ≤ 100*|(c-a).2.2| by positivity) edge.nonzero.le
    have y := sy.mpr edge.transverse
    have z := sz.mpr edge.vertical
    rw [mul_pow,sq_abs,sq_abs] at y z
    simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub] at y z ⊢
    linarith only [y,z,sq_nonneg (c.1-a.1)]
  have cross : L*(c.1-a.1) ≤ c.1*a.2.2 - a.1*c.2.2 := by
    linarith only [mul_le_mul_of_nonneg_left arms.low.1 cx.le,
      mul_le_mul_of_nonneg_left arms.low.2 ax.le]
  have area : (c.1*a.2.2 - a.1*c.2.2)^2 ≤
      sq3 (c-a)*sq3 a - ((sq3 (c-a)+sq3 a-sq3 c)/2)^2 := by
    simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub]
    linarith only [sq_nonneg (c.1*a.2.1-a.1*c.2.1),sq_nonneg (c.2.1*a.2.2-a.2.1*c.2.2)]
  have h := mul_pos lp x
  linarith only [area,(sq_le_sq₀ h.le (h.le.trans cross)).mpr cross,sq_pos_of_pos h,
    mul_le_mul_of_nonneg_left up (sq_nonneg L)]

def slope (t : ℝ) (x : V2) := x.1+t*x.2

structure FlatPanel (P A C : V3) (L ε : ℝ) (a c : V2) : Prop where
  long : LongEdge (C-A)
  rise : L/2 < a.1
  positive : 0 < L
  vertical : c.1 = a.1
  upper : a.2 < c.2
  left : sq2 a = sq3 (A-P)
  right : sq2 c = sq3 (C-P)
  base : sq2 (c-a) = sq3 (C-A)
  margin : ∀ t : ℝ, |t| ≤ ε → 0 < slope t a ∧ 0 < slope t c

private theorem altitude {s d f : ℝ} (sp : 0 < s) (lp : 0 < L)
    (high : (L/2)^2*s < s*d-((s+d-f)/2)^2) :
    ∃ h u v : ℝ, L/2 < h ∧ u < v ∧ h^2+u^2 = d ∧ h^2+v^2 = f ∧ (v-u)^2 = s := by
  let y := Real.sqrt s
  let u := -((s+d-f)/2)/y
  have yp : 0 < y := Real.sqrt_pos.mpr sp
  have ys : y^2 = s := Real.sq_sqrt sp.le
  have uy : u*y = -((s+d-f)/2) := div_mul_cancel₀ _ yp.ne'
  have sq : u^2*s = ((s+d-f)/2)^2 := by
    rw [← ys, ← mul_pow,uy,ys,neg_sq]
  have leg : (L/2)^2 < d-u^2 := by
    apply lt_of_mul_lt_mul_right _ sp.le
    linarith only [high,sq]
  have dp := (sq_nonneg _).trans_lt leg
  let h := Real.sqrt (d-u^2)
  have hp : 0 < h := Real.sqrt_pos.mpr dp
  have hs : h^2 = d-u^2 := Real.sq_sqrt dp.le
  exact ⟨h,u,u+y,(sq_lt_sq₀ (by positivity) hp.le).mp (leg.trans_eq hs.symm),
    by linarith only [yp], by linarith only [hs],by linarith only [hs,uy,ys],
    by rw [add_sub_cancel_left,ys]⟩

theorem flatten_panel (arms : Arms θ L (A-P) (C-P))
    (tp : 0 < θ) (small : θ ≤ 1/10) (lp : 0 < L)
    (extentA : ε^2*sq3 (A-P) ≤ (L/2)^2)
    (extentC : ε^2*sq3 (C-P) ≤ (L/2)^2) :
    ∃ a c, FlatPanel P A C L ε a c := by
  have high := arm_height arms tp small lp
  have long := long_arms arms tp small lp
  rw [sub_sub_sub_cancel_right] at high long
  have sp : 0 < sq3 (C-A) := (sq_pos_of_pos long.nonzero).trans_le (sq3_x _)
  obtain ⟨h,u,v,hp,uv,hu,hv,vu⟩ := altitude sp lp high
  have tilt (y : ℝ) (bound : ε^2*(h^2+y^2) ≤ (L/2)^2)
      (t : ℝ) (ht : |t| ≤ ε) : 0 < slope t (h,y) := by
    have low : t^2 ≤ ε^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg t)
        ((abs_nonneg _).trans ht)).mpr ht
    have le : (t*y)^2 ≤ (L/2)^2 := by
      rw [mul_pow]
      exact (mul_le_mul low (le_add_of_nonneg_left (sq_nonneg h))
        (sq_nonneg y) (sq_nonneg ε)).trans bound
    have z := (abs_le.mp (abs_le_of_sq_le_sq le (by positivity))).1
    change 0 < h+t*y
    linarith only [hp,z]
  refine ⟨(h,u),(h,v),long,hp,lp,rfl,uv,?_,?_,?_,?_⟩
  · simpa only [sq2,dot2,pow_two] using hu
  · simpa only [sq2,dot2,pow_two] using hv
  · simpa [sq2,dot2,pow_two] using vu
  · intro t ht
    exact ⟨tilt u (by rw [hu]; exact extentA) t ht,tilt v (by rw [hv]; exact extentC) t ht⟩

variable {a c : V2}

theorem FlatPanel.pos (h : FlatPanel P A C L ε a c) : 0 < a.1 :=
  (half_pos h.positive).trans h.rise

theorem FlatPanel.map (h : FlatPanel P A C L ε a c) :
    ∃ g : V3 → V2, g P = 0 ∧ g A = a ∧ g C = c ∧
      ∀ x y, triangle P A C x → triangle P A C y → sq2 (g x-g y) = sq3 (x-y) := by
  have nz (x : V2) (b : V3) (xp : 0 < x.1) (eq : sq2 x = sq3 (b-P)) : b ≠ P := by
    intro k
    subst b
    have p : 0 < sq2 x := add_pos_of_pos_of_nonneg (mul_pos xp xp) (mul_self_nonneg _)
    rw [eq] at p
    simp [sq3,dot3] at p
  have ap := nz a A h.pos h.left
  have cp := nz c C (h.pos.trans_eq h.vertical.symm) h.right
  have ca : C ≠ A := by
    intro eq
    have e := h.long.nonzero
    simp [eq] at e
  let g := fun x : V3 => if x = P then (0:V2) else if x = A then a else c
  have gp : g P = 0 := by simp [g]
  have ga : g A = a := by simp [g,ap]
  have gc : g C = c := by simp [g,cp,ca]
  have sym (x y : V3) (e : sq2 (g x-g y) = sq3 (x-y)) : sq2 (g y-g x) = sq3 (y-x) := by
    simp only [sq2,dot2,sq3,dot3,Prod.fst_sub,Prod.snd_sub] at e ⊢
    linarith only [e]
  have id (x : V3) : sq2 (g x-g x) = sq3 (x-x) := by simp [sq2,sq3,dot2,dot3]
  have left : sq2 (g A-g P) = sq3 (A-P) := by rw [ga,gp,sub_zero,h.left]
  have right : sq2 (g C-g P) = sq3 (C-P) := by rw [gc,gp,sub_zero,h.right]
  have base : sq2 (g C-g A) = sq3 (C-A) := by rw [gc,ga,h.base]
  refine ⟨g,gp,ga,gc,?_⟩
  rintro x y (rfl|rfl|rfl) (rfl|rfl|rfl) <;>
    first | exact id _ | exact left | exact right | exact base | apply sym; assumption

theorem slope_sum (t r s : ℝ) (x y : V2) :
    slope t (r • x+s • y) = r*slope t x+s*slope t y := by
  simp [slope]
  ring

def Half (t : ℝ) : Set V2 := {x | slope t x ≤ 0}

def Outer (t : ℝ) : Set V2 := {x | x = 0 ∨ 0 < slope t x}

theorem half_convex (t : ℝ) : Convex ℝ (Half t) := by
  intro x hx y hy r s hr hs _
  change slope t _ ≤ 0
  rw [slope_sum]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr hx)
    (mul_nonpos_of_nonneg_of_nonpos hs hy)

theorem outer_convex (t : ℝ) : Convex ℝ (Outer t) := by
  intro x hx y hy r s hr hs eq
  rcases hr.eq_or_lt with z|pr
  · simpa [← z,show s = 1 by linarith only [eq,z]] using hy
  rcases hs.eq_or_lt with z|ps
  · simpa [← z,show r = 1 by linarith only [eq,z]] using hx
  change _ = 0 ∨ 0 < slope t _
  rw [slope_sum]
  rcases hx with rfl|a <;> rcases hy with rfl|b
  · left; simp
  · right; simpa [slope] using mul_pos ps b
  · right; simpa [slope] using mul_pos pr a
  · exact .inr (add_pos (mul_pos pr a) (mul_pos ps b))

theorem outer_polygon {g : V3 → V2} (gp : g P = 0)
    (h : FlatPanel P A C L ε (g A) (g C)) {t : ℝ} (ht : |t| ≤ ε) :
    polygon (triangle P A C) g ⊆ Outer t := by
  apply convexHull_min _ (outer_convex _)
  rintro _ ⟨x,hx,rfl⟩
  rcases (show x = P ∨ x = A ∨ x = C from hx) with rfl|rfl|rfl
  · exact Or.inl gp
  · exact Or.inr (h.margin t ht).1
  · exact Or.inr (h.margin t ht).2

variable {F : Type} {shape : F → V3 → Prop}

structure Backed (d : Development shape) (f : F) (P : V3) (L ε : ℝ) : Prop where
  connected : d.connected
  joint : shape f P
  atOrigin : d.place f P = 0
  span : ∀ k x, shape k x → (d.place k x).1 ≤ L/2
  supports : ∀ k, ∃ t, |t| ≤ ε ∧ ∀ x, shape k x → slope t (d.place k x) ≤ 0

open Relation

theorem add_panel {d : Development shape} {f : F} (back : Backed d f P L ε)
    (h : FlatPanel P A C L ε a c) :
    ∃ D : Development (addFace shape P A C), Ready D none A C ∧
      (∀ i, D.place (some i) = d.place i) ∧
      D.place none P = 0 ∧ D.place none A = a ∧ D.place none C = c := by
  obtain ⟨g,gp,ga,gc,rigid⟩ := h.map
  have apart (k : F) : Disjoint (interior (polygon (shape k) (d.place k)))
      (interior (polygon (triangle P A C) g)) := by
    obtain ⟨t,ht,sup⟩ := back.supports k
    have behind : polygon (shape k) (d.place k) ⊆ Half t := by
      apply convexHull_min _ (half_convex _)
      rintro _ ⟨x,p,rfl⟩
      exact sup x p
    have front := outer_polygon gp (A := A) (C := C) (L := L)
      (by rw [ga,gc]; exact h) ht
    apply apart_of_point
    exact fun _ x y => (front y).resolve_right (not_lt.mpr (behind x))
  let m : Option F → V3 → V2 := fun k => k.elim g d.place
  let D : Development (addFace shape P A C) := allJoints _ m
    (by
      rintro (_|k)
      · exact rigid
      · exact d.rigid k)
    (by
      rintro (_|i) (_|j) ne
      · exact False.elim (ne rfl)
      · exact (apart j).symm
      · exact apart i
      · exact d.apart i j (fun e => ne (congrArg _ e)))
  have path (i j : F) : ReflTransGen D.retained (some i) (some j) :=
    ReflTransGen.lift some (fun _ _ e => d.contact _ _ e) i j (back.connected i j)
  have same : g P = d.place f P := gp.trans back.atOrigin.symm
  have out : D.retained (some f) none := ⟨P,back.joint,Or.inl rfl,same.symm⟩
  have inn : D.retained none (some f) := ⟨P,Or.inl rfl,back.joint,same⟩
  have top : D.place none C = c := gc
  have low : D.place none A = a := ga
  have near : D.place none P = 0 := gp
  refine ⟨D,?_,fun _ => rfl,gp,ga,gc⟩
  refine ⟨?_,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl),h.long,?_,?_,?_,?_,?_⟩
  · rintro (_|i) (_|j)
    · exact .refl
    · exact (path f j).head inn
    · exact (path i f).tail out
    · exact path _ _
  · rw [top,low]
    exact sub_pos.mpr h.upper
  · rw [top,low,Prod.fst_sub,Prod.snd_sub,h.vertical,sub_self,abs_zero]
    exact sub_nonneg.mpr h.upper.le
  · intro x hx
    rw [top,low]
    rcases (show x = P ∨ x = A ∨ x = C from hx) with rfl|rfl|rfl
    · rw [near]
      simp [front,Plane.det,h.vertical]
      exact mul_nonneg h.pos.le (sub_nonneg.mpr h.upper.le)
    · simp [low,front,Plane.det]
    · simp [top,front,Plane.det,mul_comm]
  · intro x hx
    rcases (show x = P ∨ x = A ∨ x = C from hx) with rfl|rfl|rfl
    · left; rw [near,low]; exact h.pos.le
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl
  · rintro (_|j) ne x hx
    · exact False.elim (ne rfl)
    rw [top,low,h.vertical]
    have lt := (back.span j x hx).trans_lt h.rise
    exact ⟨lt,lt⟩

end VertexDecision.Branches
