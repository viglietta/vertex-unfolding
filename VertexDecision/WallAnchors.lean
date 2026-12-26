import VertexDecision.WallFrame

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Plane Cell Filter _root_.Topology

def fitted (p q a : V2) (H u : ℝ) : Frame :=
  ⟨p,q,H,Cell.turn p q a / (sq2 (q-p) * (H-u))⟩

structure Mounted (C : Frame) (a b : V2) (u v : ℝ) : Prop where
  positive : C.Good
  fromA : C.plan (C.chart a u) = a
  fromB : C.plan (C.chart b v) = b
  belowA : u < C.H
  belowB : v < C.H
  base : (a = b ∧ u = v) ∨
    (0 < Cell.turn (C.chart b v) (C.chart a u) (0,0) ∧
      0 < Cell.turn (C.chart b v) (C.chart a u) (1,0))

variable {a b p q : V2} {u v H l : ℝ}

theorem make (hu : u < H) (hv : v < H) (hp : 0 < Cell.turn p q a)
    (line : Cell.turn p q a * (H-v) = Cell.turn p q b * (H-u))
    (bottom : (a = b ∧ u = v) ∨ (0 < Cell.turn b a p ∧ 0 < Cell.turn b a q)) :
    Mounted (fitted p q a H u) a b u v := by
  let C := fitted p q a H u
  have pos := Cell.edge_sq hp
  have m := sub_pos.mpr hu
  have g : C.Good := mul_pos (div_pos hp (mul_pos pos m)) pos
  have e : C.angle * (H-u) = Cell.turn p q a := by
    unfold C Frame.angle Frame.span fitted
    dsimp only
    rw [mul_assoc,div_mul_cancel₀ _ (mul_pos pos m).ne']
  have f : C.angle * (H-v) = Cell.turn p q b := by
    apply mul_right_cancel₀ m.ne'
    rw [mul_right_comm,e,line]
  have r := C.extension a u pos e.symm
  have s := C.extension b v pos f.symm
  refine ⟨g,r,s,hu,hv,bottom.imp id ?_⟩
  intro k
  have transfer (x : V2) (t : 0 < Cell.turn b a (C.plan x)) :
      0 < Cell.turn (C.chart b v) (C.chart a u) x := by
    have eq := C.signs (C.chart b v) (C.chart a u) x
    rw [r,s] at eq
    exact pos_of_mul_pos_right (eq ▸ t) g.le
  exact ⟨transfer _ (by rw [C.home]; exact k.1),transfer _ (by rw [C.away]; exact k.2)⟩

theorem edge_above (d : a.1 ≠ b.1) (hl : 0 < l) (hu : u < H) (hv : v < H)
    (x : ℝ) (hx : 0 < phase a b x) (kx : phase a b x < 1) :
    0 < Cell.turn b a (raise a b u v l x H) := by
  have t := det_raise d u v l b.1 a.1 x v u H
  rw [atB d,atA] at t
  have f : x - a.1 = phase a b x * (b.1 - a.1) :=
    (div_mul_cancel₀ _ (sub_ne_zero.mpr d.symm)).symm
  have k : (x-b.1)*(u-v) - (a.1-b.1)*(H-v) =
      (b.1-a.1) * ((1-phase a b x)*(H-u) + phase a b x*(H-v)) := by
    linear_combination (u-v)*f
  rw [t,k,← mul_assoc, mul_assoc l,← sq]
  exact mul_pos (mul_pos hl (sq_pos_of_ne_zero (sub_ne_zero.mpr d.symm)))
    (add_pos (mul_pos (sub_pos.mpr kx) (sub_pos.mpr hu)) (mul_pos hx (sub_pos.mpr hv)))

theorem mounted_edge (d : a.1 ≠ b.1) (hl : 0 < l) (hu : u < H) (hv : v < H)
    (x y : ℝ) (h : Trim a b (raise a b u v l x H) (raise a b u v l y H)) :
    Mounted (fitted (raise a b u v l x H) (raise a b u v l y H) a H u) a b u v := by
  let p := raise a b u v l x H
  let q := raise a b u v l y H
  have t : Cell.turn p q a = l*(b.1-a.1)*(y-x)*(H-u) := by
    have f := det_raise d u v l x y a.1 H H u
    rw [atA] at f
    unfold p q
    rw [f]
    ring
  have r : Cell.turn p q b = l*(b.1-a.1)*(y-x)*(H-v) := by
    have f := det_raise d u v l x y b.1 H H v
    rw [atB d] at f
    unfold p q
    rw [f]
    ring
  have k : y-x = (phase a b y - phase a b x)*(b.1-a.1) := by
    unfold phase
    rw [sub_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr d.symm),
      div_mul_cancel₀ _ (sub_ne_zero.mpr d.symm)]
    ring
  refine make hu hv ?_ ?_ (.inr ⟨edge_above d hl hu hv x h.1 (h.2.1.trans h.2.2),
      edge_above d hl hu hv y (h.1.trans h.2.1) h.2.2⟩)
  · change 0 < Cell.turn p q a
    rw [t,k,mul_comm (phase a b y - phase a b x),← mul_assoc,mul_assoc l,← sq]
    exact mul_pos (mul_pos (mul_pos hl (sq_pos_of_ne_zero (sub_ne_zero.mpr d.symm)))
      (sub_pos.mpr h.2.1)) (sub_pos.mpr hu)
  · change Cell.turn p q a * (H-v) = Cell.turn p q b * (H-u)
    rw [t,r,mul_right_comm]

theorem mounted_corner (hu : u < H) (hp : 0 < Cell.turn a p q) :
    Mounted (fitted p q a H u) a a u u :=
  make hu hu (by rwa [← Cell.rotate]) rfl (.inl ⟨rfl,rfl⟩)

end VertexDecision.Cap.WallLine
