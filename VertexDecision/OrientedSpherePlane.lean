import VertexDecision.OrientedSphereBase
import VertexDecision.Isometric
import VertexDecision.Cell

noncomputable section
namespace VertexDecision.Direction
open Flare Plane Cap.Patch Relation
open scoped Classical

variable {V F : Type} {u : F → V → Prop} {a : V → V → Prop}

def Left (b : V → Prop) (z : V → V2) (i j : V) :=
  ∀ x, b x → x ≠ i → x ≠ j → 0 < Cell.turn (z i) (z j) (z x)

def Rigid (S : V3 → Prop) (g : V3 → V2) :=
  ∀ x y, S x → S y → sq2 (g x-g y) = sq3 (x-y)

private theorem Gram (v w z : V2) :
    det v w * det v z = sq2 v * dot2 w z - dot2 v w * dot2 v z := by
  simp only [sq2,dot2,det]
  ring

private theorem dots {S : V3 → Prop} {g : V3 → V2} (rigid : Rigid S g)
    {x y z : V3} (hx : S x) (hy : S y) (hz : S z) :
    dot2 (g y - g x) (g z - g x) = dot3 (y-x) (z-x) := by
  have p := rigid y x hy hx
  have q := rigid z x hz hx
  have r := rigid y z hy hz
  simp only [sq2,sq3,dot2,dot3,Prod.fst_sub,Prod.snd_sub] at *
  linear_combination (p+q-r)/2

theorem invariant {S : V3 → Prop} {g t : V3 → V2} (m : Rigid S g) (n : Rigid S t)
    {i j x y : V3} (hi : S i) (hj : S j) (hx : S x) (hy : S y) :
    Cell.turn (g i) (g j) (g x) * Cell.turn (g i) (g j) (g y) =
      Cell.turn (t i) (t j) (t x) * Cell.turn (t i) (t j) (t y) := by
  unfold Cell.turn
  rw [Gram,Gram,m _ _ hj hi,n _ _ hj hi,dots m hi hx hy,dots n hi hx hy,
    dots m hi hj hx,dots n hi hj hx,dots m hi hj hy,dots n hi hj hy]

private theorem sign_same {r x y : ℝ} (a : 0 < r*x) (b : 0 < r*y) : 0 < x*y := by
  rcases mul_pos_iff.mp a with h|h
  · exact mul_pos h.2 (pos_of_mul_pos_right b h.1.le)
  exact mul_pos_of_neg_of_neg h.2 (neg_of_mul_pos_right b h.1.le)

variable [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a) {f : F} {g : V3 → V2}

include h

theorem corner {x : V} (hx : u f x) : s f (p x) := by
  rw [h.corners]
  exact ⟨x,hx,rfl⟩

theorem chart (f : F) : ∃ t, Isometric (s f) t := by
  obtain ⟨x,hx⟩ := h.occupied f
  exact Isometric.exists_of_flat (h.planar f) (corner h hx)

theorem turn_product (m : Rigid (s f) g) {i j x y : V}
    (edge : a i j) (fi : u f i) (fj : u f j) (fx : u f x) (fy : u f y)
    (xi : x ≠ i) (xj : x ≠ j) (yi : y ≠ i) (yj : y ≠ j) :
    0 < Cell.turn (g (p i)) (g (p j)) (g (p x)) * Cell.turn (g (p i)) (g (p j)) (g (p y)) := by
  obtain ⟨t,c⟩ := chart h f
  rw [invariant m c.dist (corner h fi) (corner h fj) (corner h fx) (corner h fy)]
  obtain ⟨l,b,d,pos⟩ := h.convex _ _ _ edge fi fj
  obtain ⟨n,r,k⟩ := c.forms l
  rw [k _ (corner h fi)] at b
  rw [k _ (corner h fj)] at d
  let v := t (p j) - t (p i)
  have ortho : dot2 v n = 0 := by
    simp only [v,dot2,Prod.fst_sub,Prod.snd_sub] at *
    linear_combination b-d
  have vn : v ≠ 0 := fun e => h.simple i
    ((h.distinct (c.inj (corner h fj) (corner h fi) (sub_eq_zero.mp e))) ▸ edge)
  have len : 0 < sq2 v := by
    simp only [sq2,dot2]
    by_contra! z
    apply vn
    apply Prod.ext <;> simp <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  have test (w : V) (fw : u f w) (wi : w ≠ i) (wj : w ≠ j) :
      0 < -det v n * Cell.turn (t (p i)) (t (p j)) (t (p w)) := by
    have a := pos _ fw wi wj
    rw [k _ (corner h fw)] at a
    have wneg : dot2 n (t (p w) - t (p i)) < 0 := by
      simp only [dot2,Prod.fst_sub,Prod.snd_sub] at b a ⊢
      linarith only [a,b]
    change 0 < -det v n * det v _
    rw [neg_mul,Gram,ortho,zero_mul,sub_zero]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg len wneg)
  exact sign_same (test x fx xi xj) (test y fy yi yj)

theorem turn_ne (m : Rigid (s f) g) {i j x : V}
    (edge : a i j) (fi : u f i) (fj : u f j) (fx : u f x) (xi : x ≠ i) (xj : x ≠ j) :
    Cell.turn (g (p i)) (g (p j)) (g (p x)) ≠ 0 :=
  left_ne_zero_of_mul (turn_product h m edge fi fj fx fx xi xj xi xj).ne'

theorem left_iff (m : Rigid (s f) g) {i j x : V}
    (edge : a i j) (fi : u f i) (fj : u f j) (fx : u f x) (xi : x ≠ i) (xj : x ≠ j) :
    Left (u f) (g ∘ p) i j ↔ 0 < Cell.turn (g (p i)) (g (p j)) (g (p x)) := by
  refine ⟨fun k => k x fx xi xj,?_⟩
  intro z y fy yi yj
  exact pos_of_mul_pos_right (turn_product h m edge fi fj fx fy xi xj yi yj) z.le

theorem left_reverse (m : Rigid (s f) g) {i j : V}
    (edge : a i j) (fi : u f i) (fj : u f j) :
    Left (u f) (g ∘ p) i j ↔ ¬ Left (u f) (g ∘ p) j i := by
  obtain ⟨x,_,fx,xi,xj⟩ := third h fi j
  have e : Cell.turn (g (p j)) (g (p i)) (g (p x)) =
      - Cell.turn (g (p i)) (g (p j)) (g (p x)) := by
    simp only [Cell.turn,det,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [left_iff h m edge fi fj fx xi xj,left_iff h m (h.both _ _ edge) fj fi fx xj xi,e]
  have q := turn_ne h m edge fi fj fx xi xj
  rcases q.lt_or_gt with t|t <;> constructor <;> intro w <;> linarith

theorem left_through (m : Rigid (s f) g) {i j k : V} (n : j ≠ k)
    (ij : a i j) (ik : a i k) (fi : u f i) (fj : u f j) (fk : u f k) :
    Left (u f) (g ∘ p) i j ↔ ¬ Left (u f) (g ∘ p) i k := by
  have ki : k ≠ i := fun e => h.simple i (e ▸ ik)
  have ji : j ≠ i := fun e => h.simple i (e ▸ ij)
  have e : Cell.turn (g (p i)) (g (p k)) (g (p j)) =
      - Cell.turn (g (p i)) (g (p j)) (g (p k)) := by
    simp only [Cell.turn,det]
    ring
  rw [left_iff h m ij fi fj fk ki n.symm,left_iff h m ik fi fk fj ji n,e]
  have q := turn_ne h m ij fi fj fk ki n.symm
  rcases q.lt_or_gt with t|t <;> constructor <;> intro w <;> linarith

omit h in
def Agrees (D : Direction u a) (p : V → V3) (f : F) (g : V3 → V2) :=
  ∀ i j x, a i j → u f i → u f j → u f x → x ≠ i → x ≠ j →
    (D.forward f i j ↔ 0 < Cell.turn (g (p i)) (g (p j)) (g (p x)))

theorem agrees (D : Direction u a) (m : Rigid (s f) g) {i j x : V}
    (edge : a i j) (fi : u f i) (fj : u f j) (fx : u f x) (xi : x ≠ i) (xj : x ≠ j)
    (ok : D.forward f i j ↔ 0 < Cell.turn (g (p i)) (g (p j)) (g (p x))) :
    D.Agrees p f g := by
  let good := fun w t => D.forward f w t ↔ Left (u f) (g ∘ p) w t
  have spread {w t : V} (e : a w t) (fw : u f w) (ft : u f t) (q : good w t) :
      ∀ y, a w y → u f y → good w y := by
    intro y wy fy
    by_cases b : y = t
    · subst y
      exact q
    exact (D.through b wy e fw fy ft).trans
      ((not_congr q).trans (left_through h m b wy e fw fy ft).symm)
  have walk (w : V) (r : ReflTransGen (fun y z => a y z ∧ u f y ∧ u f z) i w) :
      ∀ t, a w t → u f t → good w t := by
    induction r with
    | refl => exact spread edge fi fj (ok.trans (left_iff h m edge fi fj fx xi xj).symm)
    | @tail b c _ e ih =>
      have bc := h.both _ _ e.1
      exact spread bc e.2.2 e.2.1 ((D.reverse bc e.2.2 e.2.1).trans
        ((not_congr (ih c e.1 e.2.2)).trans (left_reverse h m bc e.2.2 e.2.1).symm))
  intro w t y wt fw ft fy yw yt
  exact (walk w (h.boundary f i w fi fw) t wt ft).trans (left_iff h m wt fw ft fy yw yt)

theorem agrees_of_pos (D : Direction u a) (m : Rigid (s f) g) {i j x : V}
    (edge : a i j) (fi : u f i) (fj : u f j) (fx : u f x) (xi : x ≠ i) (xj : x ≠ j)
    (fw : D.forward f i j) (pos : 0 < Cell.turn (g (p i)) (g (p j)) (g (p x))) :
    D.Agrees p f g :=
  agrees h D m edge fi fj fx xi xj (iff_of_true fw pos)

end VertexDecision.Direction
