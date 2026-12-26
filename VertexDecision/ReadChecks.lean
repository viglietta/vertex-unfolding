import VertexDecision.Scene

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (move)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ} {z : Slot}
  {i : Fin 8} {t : Test} {p : Port}

def firstPort (z : Slot) (i : Fin 8) : Port := ⟨z,i,true⟩

def U (z : Slot) (i : Fin 8) := -(firstPort z i).tangent
def V (z : Slot) (i : Fin 8) := -(firstPort z i).outward

def accessCheck (use : z.used (n+3*m)) (e : code Q z i = some (.check t)) (l : Bool) : Tap Q :=
  ⟨⟨z,i,l⟩,.check t,use,e⟩

def checkedPlate (use : z.used (n+3*m)) (e : code Q z i = some (.check t)) (l : Bool) : Main Q :=
  .inr ⟨accessCheck use e l,.inr ⟨0,by exact Nat.zero_lt_one⟩⟩

theorem post_test (p : Port) (h : ℝ) :
    (Post.offset p.base ⟨(poleAt p).ray 1,flip (poleAt p)⟩).placeAt =
      stand (center p.base-h • p.outward) (-p.tangent) (-p.outward) h := by
  funext a
  unfold Post.placeAt Post.offset Port.tangent
  rw [←pole_out]
  cases poleAt p <;> apply Prod.ext <;>
    simp [stand,keyMap,world,place,perp,center,flip,east,Pole.ray,Pole.unit,E,N] <;> ring

theorem test_image (d : Motion) (p u v : V2) (h m s : ℝ) :
    d.go '' testFace s p u v h m = testFace s (d.go p) (d.vec u) (d.vec v) h m := by
  unfold testFace stand world
  rw [Set.image_image]
  congr 1
  funext a
  simp [Motion.vec_add,Motion.vec_place,Motion.go_eq,add_assoc]

namespace Scene
variable (A : Scene Q s k)

theorem panel_at (use : z.used (n+3*m)) (e : code Q z i = some (.check t)) (l : Bool) :
    let p : Port := ⟨z,i,l⟩
    let h := if l then 0 else t.rise k
    A.region (checkedPlate use e l) = (A.motion p.owns).go ''
      testFace s (center p.base-h • p.outward) (-p.tangent) (-p.outward) h t.skew := by
  let j : Branch (accessCheck use e l).kind (accessCheck use e l).left :=
    .inr ⟨0,Nat.zero_lt_one⟩
  have h := A.linked (accessCheck use e l) j rfl
  let p : Port := ⟨z,i,l⟩
  let g := if l then 0 else t.rise k
  change A.region (checkedPlate use e l) = (A.motion p.owns).go ''
    ((Post.offset p.base ⟨(poleAt p).ray 1,flip (poleAt p)⟩).placeAt ''
      Lock.Plate.corners (station s true (.test g t.skew))) at h
  rw [post_test p g] at h
  exact h

theorem compare (use : z.used (n+3*m)) (e : code Q z i = some (.check t)) :
    let a := A.motion z.left
    let b := A.motion z.right
    facing s (a.go (focus z i)) (a.vec (U z i)) (a.vec (V z i))
      (b.go (focus z i - t.rise k • V z i)) (b.vec (U z i)) (b.vec (V z i))
      (t.rise k) t.skew := by
  have ne : checkedPlate use e true ≠ checkedPlate use e false := by
    intro h
    have x : true = false :=
      congrArg (fun a : Twigs Q => a.1.left) (Sum.inr.inj h)
    contradiction
  have d : Apart (A.region (checkedPlate use e true)) (A.region (checkedPlate use e false)) :=
    A.apart _ _ ne
  rw [A.panel_at use e true,A.panel_at use e false] at d
  change Apart ((A.motion z.left).go '' testFace s (focus z i- (0:ℝ) • (firstPort z i).outward)
      (U z i) (V z i) 0 t.skew)
    ((A.motion z.right).go '' testFace s
      (focus z i-t.rise k • (firstPort z i).peer.outward)
      (-(firstPort z i).peer.tangent) (-(firstPort z i).peer.outward)
        (t.rise k) t.skew) at d
  rw [zero_smul,sub_zero,test_image,test_image,Port.peer_outward,Port.peer_tangent] at d
  simpa only [U,V,smul_neg,neg_neg,Motion.neg_vec,facing,sub_eq_add_neg] using d

theorem compare_parallel (use : z.used (n+3*m)) (e : code Q z i = some (.check t))
    (left : Parallel (A.motion z.left).go) (right : Parallel (A.motion z.right).go) :
    let a := (A.motion z.left).shift
    let b := (A.motion z.right).shift
    facing s (focus z i) (U z i) (V z i)
      (focus z i + (b-a-t.rise k • V z i)) (U z i) (V z i)
      (t.rise k) t.skew := by
  have h := A.compare use e
  simp only [Motion.direct left,Motion.direct right,facing] at h
  have f := offset_apart (-(A.motion z.left).shift) h
  rw [offset_test,offset_test,left,right,shift,shift,Motion.go_zero,Motion.go_zero] at f
  rw [show -(A.motion z.left).shift + (focus z i + (A.motion z.left).shift) =
        focus z i by abel,
    show -(A.motion z.left).shift +
      (focus z i - t.rise k • V z i + (A.motion z.right).shift) =
      focus z i + ((A.motion z.right).shift-(A.motion z.left).shift-t.rise k • V z i)
      by abel] at f
  exact f

def gap (A : Scene Q s k) (z : Slot) (c : V2) :=
  (A.motion z.right).go (firstTip s z - (2*s^2) • N) - c

theorem relative (z : Slot) (c a : V2) :
    (A.motion z.right).go a - c =
      move s (A.gap z c) (A.motion z.right).u (A.motion z.right).v (a-firstTip s z) := by
  apply Prod.ext <;> simp [gap,Motion.go,world,place,N,move] <;> ring

theorem compare_first (use : z.used (n+3*m)) (e : code Q z i = some (.check .zero))
    (left : Parallel (A.motion z.left).go) :
    let a := A.motion z.left
    let b := A.motion z.right
    let c := a.go (firstTip s z)
    facing s (focus z i-firstTip s z) (U z i) (V z i)
      (move s (A.gap z c) b.u b.v (focus z i-firstTip s z))
      (b.vec (U z i)) (b.vec (V z i)) 0 0 := by
  have h := A.compare use e
  simp only [Motion.direct left,facing,Test.rise,Test.skew,zero_smul,sub_zero] at h
  let c := (A.motion z.left).go (firstTip s z)
  have g := offset_apart (-c) h
  rw [offset_test,offset_test,neg_add_eq_sub,neg_add_eq_sub,
    A.relative z c (focus z i)] at g
  rw [show (A.motion z.left).go (focus z i) - c = focus z i-firstTip s z by
    unfold c; rw [left,left]; abel] at g
  exact g

end Scene
end VertexDecision.Trace.Build
