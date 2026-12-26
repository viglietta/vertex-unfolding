import VertexDecision.RigidBody

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Axes)

namespace Motion

def identity : Motion := ⟨0,E,N,axes_std⟩

theorem go_eq (a : Motion) (z : V2) : a.go z = a.shift + a.vec z := rfl

theorem go_zero (a : Motion) : a.go 0 = a.shift := by simp [go_eq]

theorem back_basis (a : Motion) : Axes (a.u.1,a.v.1) (a.u.2,a.v.2) := by
  have i := a.basis.square E
  have j := a.basis.square N
  have k := a.basis.square (E+N)
  simp [E,N,dot2,sq2] at i j k
  constructor <;> simp [sq2,dot2]
  · linear_combination i
  · linear_combination j
  · linear_combination (k-i-j)/2

def rel (a b : Motion) : Motion where
  shift := a.back b.shift
  u := (dot2 a.u b.u,dot2 a.v b.u)
  v := (dot2 a.u b.v,dot2 a.v b.v)
  basis := by
    have h := axes_place a.back_basis b.basis
    simpa [place,dot2,mul_comm] using h

theorem relative (a b : Motion) (x : V2) : (a.rel b).go x = a.back (b.go x) := by
  apply Prod.ext <;> simp [rel,go,back,world,place,localAt,dot2] <;> ring

theorem same_rel (a : Motion) (x : V2) : (a.rel a).go x = x := by rw [relative,invert]

theorem go_add (a : Motion) (x y : V2) : a.go (x+y) = a.go x + a.vec y := by
  apply Prod.ext <;> simp [go,vec,world,place] <;> ring

theorem vec_smul (a : Motion) (c : ℝ) (x : V2) : a.vec (c • x) = c • a.vec x := by
  apply Prod.ext <;> simp [vec,place] <;> ring

theorem vec_e (a : Motion) : a.vec E = a.u := by simp [vec,place,E]
theorem vec_n (a : Motion) : a.vec N = a.v := by simp [vec,place,N]

theorem vec_add (a : Motion) (x y : V2) : a.vec (x+y) = a.vec x + a.vec y := by
  apply Prod.ext <;> simp [vec,place] <;> ring

theorem vec_place (a : Motion) (u v z : V2) :
    a.vec (place u v z) = place (a.vec u) (a.vec v) z := by
  apply Prod.ext <;> simp [vec,place] <;> ring

theorem direct {a : Motion} (h : Parallel a.go) (z : V2) : a.vec z = z := by
  have e := h z
  rw [go_eq,VertexDecision.Array.shift,go_zero,add_comm] at e
  exact add_right_cancel e

end Motion

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ}
   {r : Scale s k} {f : Main Q → V2 → V2}

structure Scene (Q : Fin m → Equation (Fin n)) (s k : ℝ) where
  draw : Main Q → V2 → V2
  motion : Node → Motion
  origin : ∀ z, (motion (.main 0 0)).go z = z
  isometry : ∀ a, scaled ((describe Q k a).cornerSet s) (draw a) ((describe Q k a).factor s)
  apart : ∀ a b, a ≠ b →
    Apart (draw a '' (describe Q k a).cornerSet s) (draw b '' (describe Q k b).cornerSet s)
  pin : ∀ i, draw ((graph Q).left i)
    ((describe Q k ((graph Q).left i)).atFlag s (leftFlag Q i).flag) =
    draw ((graph Q).right i)
      ((describe Q k ((graph Q).right i)).atFlag s (rightFlag Q i).flag)
  grid : ∀ a : GridPieces (n+3*m), PlacedAt Q s k draw (motion (node a.1)) (.inl a)
  twig : ∀ p : Tap Q, ∀ i : Branch p.kind p.left,
    fixed i → PlacedAt Q s k draw (motion p.port.owns) (.inr ⟨p,i⟩)

def nodeAt {L : ℕ} (M : Spine.Body L → Motion) (v : Node) : Motion := by
  classical
  exact if h : v.used L then M ((node_used v).mp h).choose else Motion.identity

theorem at_node {L : ℕ} (M : Spine.Body L → Motion) (v : Spine.Body L) :
    nodeAt M (node v) = M v := by
  have h := (node_used (node v)).mpr ⟨v,rfl⟩
  rw [nodeAt,dite_eq_left h,node_unique ((node_used _).mp h).choose_spec]

theorem describe_scene (h : Compressed (skeleton Q r) s f) : Nonempty (Scene Q s k) := by
  obtain ⟨M,u,v⟩ := poses h
  let z := nodeAt M (.main 0 0)
  refine ⟨⟨fun a => z.back ∘ f a,fun a => z.rel (nodeAt M a),z.same_rel,?_,?_,?_,?_,?_⟩⟩
  · intro a x hx y hy
    simp only [Function.comp_apply,Motion.back,localAt_dist z.basis]
    exact h.exactLength a _ hx _ hy
  · intro a b e
    rw [Set.image_comp,Set.image_comp]
    exact localAt_apart z.basis (h.apart _ _ e)
  · intro i
    exact congrArg z.back (h.joint i)
  · intro a x hx
    dsimp only [Function.comp_apply]
    rw [at_node,u a x hx,Motion.relative]
  · intro a i e x hx
    dsimp only [Function.comp_apply]
    rw [←a.owner_eq,at_node,v a i e x hx,Motion.relative]

namespace Scene
variable (A : Scene Q s k)

def F : Bodies := fun i j => (A.motion (.main i j)).go
def W : Bodies := fun i j => (A.motion (.aux i j)).go
def region (a : Main Q) := A.draw a '' (describe Q k a).cornerSet s

theorem body_eq (v : Node) : body A.F A.W v = (A.motion v).go := by cases v <;> rfl
theorem initial : Parallel (A.F 0 0) := by
  intro z
  change (A.motion (.main 0 0)).go z = z + (A.motion (.main 0 0)).go 0
  rw [A.origin,A.origin,add_zero]

theorem linked (p : Tap Q) (j : Branch p.kind p.left) (e : fixed j) :
    A.region (.inr ⟨p,j⟩) =
      (A.motion p.port.owns).go '' ((setting p j).placeAt ''
        (Branch.desc (p.rise k) p.skew p.dev.long j).cornerSet s) := by
  rw [Set.image_image]
  exact Set.image_congr (A.twig p j e)

end Scene
end VertexDecision.Trace.Build
