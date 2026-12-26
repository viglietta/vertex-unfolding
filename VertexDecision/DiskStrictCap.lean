import VertexDecision.Branches
import VertexDecision.Cell

noncomputable section
namespace VertexDecision.DiskStrict
open Flare Branches

def diagonal (p : V2) (h : ℝ) : V2 := (p.1+h,p.2-h)

structure Wing (p : V2) (h s d f : ℝ) (u : V2) : Prop where
  side : sq2 (u-p) = s
  spine : sq2 (diagonal p h-p) = d
  edge : sq2 (u-diagonal p h) = f
  west : u.1 < p.1
  below : u.2 < p.2
  turn : 0 < h*Cell.turn (diagonal p h) p u

theorem place_wing (p : V2) {s d f h : ℝ} (ne : h ≠ 0) (len : d = 2*h^2)
    (angle : 2*((s+d-f)/2)^2 < s*d) : ∃ u, Wing p h s d f u := by
  let k := (s+d-f)/(4*h)
  have eq : 4*h*k = s+d-f := mul_div_cancel₀ _ (mul_ne_zero (by norm_num) ne)
  have sharp : 4*k^2 < s := by
    rw [← eq,len] at angle
    apply lt_of_mul_lt_mul_right _ (sq_nonneg h)
    linarith only [angle]
  let r := Real.sqrt (s/2-k^2)
  have wide : k^2 < s/2-k^2 := by linarith only [sharp]
  have r2 : r^2 = s/2-k^2 := Real.sq_sqrt ((sq_nonneg _).trans wide.le)
  have kr : |k| < r := by
    apply (sq_lt_sq₀ (abs_nonneg k) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,r2]
    exact wide
  have pos := (abs_nonneg _).trans_lt kr
  let u : V2 := (p.1+k-r,p.2-k-r)
  refine ⟨u,?_,?_,?_,?_,?_,?_⟩
  · simp only [sq2,dot2,u,Prod.fst_sub,Prod.snd_sub]
    linarith only [r2]
  · simp only [sq2,dot2,diagonal,Prod.fst_sub,Prod.snd_sub]
    linarith only [len]
  · simp only [sq2,dot2,diagonal,u,Prod.fst_sub,Prod.snd_sub]
    linarith only [len,eq,r2]
  · change p.1+k-r < p.1
    linarith only [kr,le_abs_self k]
  · change p.2-k-r < p.2
    linarith only [kr,neg_le_abs k]
  · simp only [Cell.turn,Plane.det,diagonal,u,Prod.fst_sub,Prod.snd_sub]
    linarith only [mul_pos (sq_pos_of_ne_zero ne) pos]

def Exposed (n p x : V2) := dot2 n x ≤ dot2 n p ∧ (dot2 n x = dot2 n p → x = p)

theorem exposed_hull {n p : V2} {S : Set V2} (h : ∀ x ∈ S, Exposed n p x) :
    ∀ x ∈ convexHull ℝ S, Exposed n p x := by
  suffices Convex ℝ {x | Exposed n p x} from fun _ e => convexHull_min (fun x => h x) this e
  rintro x ⟨a,b⟩ y ⟨c,d⟩ u v hu hv e
  have sum : dot2 n (u • x + v • y) = u*dot2 n x + v*dot2 n y := by
    simp [dot2]
    ring
  have bound : u*dot2 n p + v*dot2 n p = dot2 n p := by rw [← add_mul,e,one_mul]
  change Exposed n p _
  rw [Exposed,sum]
  refine ⟨(add_le_add (mul_le_mul_of_nonneg_left a hu)
    (mul_le_mul_of_nonneg_left c hv)).trans_eq bound,?_⟩
  intro hit
  rcases hu.eq_or_lt with h|h
  · have k : v = 1 := by linarith only [h,e]
    simpa [← h,k] using (d (by simpa [← h,k] using hit))
  rcases hv.eq_or_lt with t|t
  · have k : u = 1 := by linarith only [t,e]
    simpa [← t,k] using (b (by simpa [← t,k] using hit))
  have m : x = p := b (a.antisymm (by
    apply le_of_mul_le_mul_left _ h
    linarith only [bound,hit,mul_le_mul_of_nonneg_left c hv]))
  have l : y = p := d (c.antisymm (by
    apply le_of_mul_le_mul_left _ t
    linarith only [bound,hit,mul_le_mul_of_nonneg_left a hu]))
  rw [m,l,← add_smul,e,one_smul]

theorem extreme {n p x y : V2} (a : dot2 n x < dot2 n p) (b : dot2 n y < dot2 n p) :
    ∀ z ∈ Tri p x y, Exposed n p z := by
  apply exposed_hull
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro z (rfl|rfl|rfl)
  · exact ⟨le_rfl,fun _ => rfl⟩
  · exact ⟨a.le,fun e => (a.ne e).elim⟩
  · exact ⟨b.le,fun e => (b.ne e).elim⟩

theorem tip_intersection {w p u q v : V2}
    (a : p.1 < w.1) (b : u.1 < w.1) (c : w.1 < q.1) (d : w.1 < v.1) :
    Tri w p u ∩ Tri w q v = {w} := by
  apply Set.Subset.antisymm
  · rintro z ⟨x,y⟩
    have left := extreme (n := (1,0)) (p := w) (x := p) (y := u)
      (by simpa [dot2] using a) (by simpa [dot2] using b) z x
    have right := extreme (n := (-1,0)) (p := w) (x := q) (y := v)
      (by simpa [dot2] using c) (by simpa [dot2] using d) z y
    apply Set.mem_singleton_iff.mpr
    exact left.2 (left.1.antisymm (by simpa [dot2] using right.1))
  · apply Set.singleton_subset_iff.mpr
    exact ⟨subset_convexHull ℝ _ (by simp),subset_convexHull ℝ _ (by simp)⟩

structure Join (A B C W : V3) (p w q u v : V2) : Prop where
  first : sq2 (u-p) = sq3 (A-B)
  left : sq2 (w-p) = sq3 (W-B)
  leftSide : sq2 (u-w) = sq3 (W-A)
  last : sq2 (v-q) = sq3 (C-B)
  right : sq2 (w-q) = sq3 (W-B)
  rightSide : sq2 (v-w) = sq3 (W-C)
  direction₁ : 0 < Cell.turn w p u
  direction₂ : 0 < Cell.turn w v q
  uWest : u.1 < p.1
  uBelow : u.2 < p.2
  vWest : v.1 < q.1
  vBelow : v.2 < q.2
  start : p.1 < w.1
  finish : w.1 < v.1
  contact : Tri w p u ∩ Tri w q v = {w}

theorem join {A B C W : V3} (left : LongEdge (A-B)) (right : LongEdge (C-B))
    (high : HighTip (W-B)) (short : 2*sq3 (C-B) < sq3 (W-B)) (p : V2) :
    ∃ (h : ℝ) (u v : V2), 0 < h ∧ sq3 (W-B) = 2*h^2 ∧
      Join A B C W p (diagonal p h) (diagonal p (2*h)) u v := by
  let h := Real.sqrt (sq3 (W-B)/2)
  have wp := (sq_pos_of_pos high.height).trans_le (sq3_z _)
  have hp : 0 < h := Real.sqrt_pos.mpr (half_pos wp)
  have eq : sq3 (W-B) = 2*h^2 := by
    unfold h
    rw [Real.sq_sqrt (half_pos wp).le]
    ring
  let q := diagonal p (2*h)
  let w := diagonal p h
  have angle (D : V3) (l : LongEdge (D-B)) :
      2*((sq3 (D-B)+sq3 (W-B)-sq3 (W-D))/2)^2 < sq3 (D-B)*sq3 (W-B) := by
    rw [show (sq3 (D-B)+sq3 (W-B)-sq3 (W-D))/2 = dot3 (D-B) (W-B) by
      simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub]; ring]
    exact tip_angle l high
  obtain ⟨u,a⟩ := place_wing p hp.ne' eq (angle A left)
  obtain ⟨v,b⟩ := place_wing q (neg_ne_zero.mpr hp.ne') (by rwa [neg_sq]) (angle C right)
  have mid : diagonal q (-h) = w := by
    ext <;> simp [diagonal,w,q] <;> ring
  have t := b.turn
  have s := b.spine
  have l := b.edge
  rw [mid] at t s l
  have start : p.1 < w.1 := by simp [w,diagonal,hp]
  have finish : w.1 < v.1 := by
    have gap : (v.1-q.1)^2 < h^2 := by
      have g := b.side
      simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at g
      linarith only [short,eq,g,sq_nonneg (v.2-q.2)]
    have gt := (abs_lt.mp (abs_lt_of_sq_lt_sq gap hp.le)).1
    simp only [w,q,diagonal] at gt ⊢
    linarith only [gt]
  have turn : Cell.turn w v q = -Cell.turn w q v := by simp [Cell.turn,Plane.det]; ring
  exact ⟨h,u,v,hp,eq,a.side,a.spine,a.edge,b.side,s,l,pos_of_mul_pos_right a.turn hp.le,
    by rw [turn]; exact pos_of_mul_pos_right (by rwa [mul_neg,← neg_mul] : 0 < h*(-Cell.turn w q v)) hp.le,
    a.west,a.below,b.west,b.below,start,finish,
    tip_intersection start (a.west.trans start) (finish.trans b.west) finish⟩

end VertexDecision.DiskStrict
