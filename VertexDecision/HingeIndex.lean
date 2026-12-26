import VertexDecision.ReadChecks

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ} {z : Slot}

def top (s : ℝ) (z : Slot) (l : Bool) :=
  if l then firstTip s z else firstTip s z - (2*s^2) • N

def tang (l : Bool) := if l then -E else E
def normv (l : Bool) := if l then -N else N

def sitePost (z : Slot) (l : Bool) (i : ℕ) : Post :=
  Post.offset (firstPort z 3).base (hingePost l i)

theorem post_tip (s : ℝ) (z : Slot) (l : Bool) :
    (sitePost z l 7).placeAt = stand (top s z l) (tang l) (normv l) (-(s^2)) := by
  funext x
  cases l <;> apply Prod.ext <;>
    simp [sitePost,Post.offset,hingePost,Post.placeAt,keyMap,center,world,place,stand,
      firstTip,Slide.N,top,tang,normv,Pole.unit,east,E,N,firstPort,focus,Port.base] <;> ring

theorem post_arm (s : ℝ) (z : Slot) (l : Bool) (i : Arm) :
    (sitePost z l i.val).placeAt = keyMap (anchorArm s (top s z l) (tang l) (normv l) i)
      (tang l) (normv l) := by
  funext x
  cases l <;> apply Prod.ext <;>
    simp [sitePost,Post.offset,hingePost,i.isLt,Post.placeAt,keyMap,center,world,place,
      firstTip,Slide.N,top,tang,normv,Pole.unit,east,E,N,firstPort,focus,Port.base,anchorArm,xArm,yArm] <;>
      ring

def hTap (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (l : Bool) : Tap Q :=
  ⟨⟨z,3,l⟩,.hinge,use,e⟩

def hPlate (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (l : Bool) (i : Fin 9) :
    Main Q := .inr ⟨hTap use e l,.inr i⟩

def serialH : HingeIndex → Bool × Fin 9
  | .inl (.inl l) => (!l,7)
  | .inl (.inr l) => (l,8)
  | .inr (.inl i) => (true,⟨i.val,by omega⟩)
  | .inr (.inr i) => (false,⟨i.val,by omega⟩)

theorem serialH_inj : Function.Injective serialH := by
  rintro ((b|b)|i|i) ((d|d)|j|j) e <;> simp [serialH,Fin.ext_iff] at e ⊢ <;> first | exact e | omega

def hFace (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (i : HingeIndex) :=
  hPlate use e (serialH i).1 (serialH i).2

theorem hFace_inj (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) :
    Function.Injective (hFace use e) := by
  have aux : Function.Injective (fun a : Bool × Fin 9 => hPlate use e a.1 a.2) := by
    rintro ⟨b,i⟩ ⟨c,j⟩ k
    have eq : b=c := congrArg (fun t : Twigs Q => t.1.left) (Sum.inr.inj k)
    subst c
    exact Prod.ext rfl (Sum.inr.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj k)).2))
  exact aux.comp serialH_inj

theorem hPair (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) :
    ∃ a : Spine.Hinge (n+3*m), pin a = z :=
  let t := hTap use e true
  let a := (Tap.source t rfl).choose
  ⟨a,(congrArg (fun u : Tap Q => u.port.slot) (Tap.source t rfl).choose_spec).symm⟩

namespace Scene
variable (A : Scene Q s k)

def localAt (c : V2) (i : Main Q) (x : V2) := A.draw i x - c
def area (c : V2) (i : Main Q) := A.localAt c i '' (describe Q k i).cornerSet s

theorem away (c : V2) (i j : Main Q) (ne : i ≠ j) : Apart (A.area c i) (A.area c j) := by
  have h (i : Main Q) : A.area c i = offsetBy (-c) (A.region i) := by
    rw [area,region,offsetBy,Set.image_image]
    congr 1
    funext x; simp [localAt,neg_add_eq_sub]
  rw [h,h]
  exact offset_apart _ (A.apart i j ne)

theorem link_eq (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (c : V2) :
    A.localAt c (hPlate use e true 8) E = A.localAt c (hPlate use e false 8) E := by
  obtain ⟨a,rfl⟩ := hPair use e
  exact congrArg (·-c) (A.pin (.inr (.inr a)))

theorem link_pin (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (l : Bool) :
    A.draw (hPlate use e l 8) 0 = (A.motion (hTap use e l).port.owns).go (top s z l) := by
  let j : Branch (hTap use e l).kind (hTap use e l).left := .inr (8 : Fin 9)
  have h : A.draw (hPlate use e l 7) (0,5/2*(3-s^2)) = A.draw (hPlate use e l 8) 0 :=
    A.pin (.inr (.inl ⟨hTap use e l,j⟩))
  let u : Branch (hTap use e l).kind (hTap use e l).left := .inr (7 : Fin 9)
  have x : (0,5/2*(3-s^2)) ∈ Lock.Plate.corners (station s true .tether) := by
    simp [Lock.Plate.corners,station,front,tip]
  rw [← h]
  refine (A.twig (hTap use e l) u rfl _ x).trans ?_
  apply congrArg
  change (sitePost z l 7).placeAt (0,5/2*(3-s^2)) = _
  rw [post_tip]
  apply Prod.ext <;> simp [stand,world,place] <;> ring

theorem link_marked (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (l : Bool) (c : V2) :
    marked s ((Lock.delta s)^2) ((A.motion (hTap use e l).port.owns).go (top s z l)-c)
      (A.localAt c (hPlate use e true 8) E) (A.localAt c (hPlate use e l 8)) := by
  refine ⟨by simp only [localAt,A.link_pin],?_,?_⟩
  · cases l
    · exact (A.link_eq use e c).symm
    · rfl
  · intro x hx y hy
    rw [localAt,localAt,sub_sub_sub_cancel_right]
    exact A.isometry _ _ hx _ hy

end Scene
end VertexDecision.Trace.Build
