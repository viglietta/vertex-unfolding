import VertexDecision.HingeIndex

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Axes)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ} {z : Slot}

theorem arm_motion (d : Motion) (o u v c x : V2) (s : ℝ) (i : Arm) :
    d.go (keyMap (anchorArm s o u v i) u v x) - c =
      keyMap (anchorArm s (d.go o-c) (d.vec u) (d.vec v) i) (d.vec u) (d.vec v) x := by
  apply Prod.ext <;> simp [anchorArm,Motion.go,keyMap,world,place,Motion.vec] <;> ring

theorem tip_motion (d : Motion) (o u v c x : V2) (h : ℝ) :
    d.go (stand o u v h x) - c = stand (d.go o-c) (d.vec u) (d.vec v) h x := by
  apply Prod.ext <;> simp [Motion.go,stand,world,place,Motion.vec] <;> ring

namespace Scene

variable (A : Scene Q s k)

theorem tip_at (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (l : Bool) (c : V2) :
    let d := A.motion (hTap use e l).port.owns
    A.area c (hPlate use e l 7) =
      tetherFace s (d.go (top s z l)-c) (d.vec (tang l)) (d.vec (normv l)) := by
  let i : Branch (hTap use e l).kind (hTap use e l).left := .inr (7 : Fin 9)
  let d := A.motion (hTap use e l).port.owns
  apply Set.image_congr
  intro x hx
  rw [localAt]
  change A.draw (.inr ⟨hTap use e l,i⟩) x - c = _
  rw [A.twig (hTap use e l) i rfl _ hx]
  change d.go ((sitePost z l 7).placeAt x) - c = _
  rw [post_tip,tip_motion]

theorem arm_at (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (l : Bool) (c : V2) (j : Arm) :
    let d := A.motion (hTap use e l).port.owns
    A.area c (hPlate use e l ⟨j.val,by omega⟩) =
      arm s (d.go (top s z l)-c) (d.vec (tang l)) (d.vec (normv l)) j := by
  let i : Branch (hTap use e l).kind (hTap use e l).left := .inr (⟨j.val,by omega⟩ : Fin 9)
  have fx : fixed i := by fin_cases j <;> rfl
  have eq : (describe Q k (.inr ⟨hTap use e l,i⟩)).cornerSet s =
      Lock.Plate.corners (ordinary s (southArm j) (eastArm j) (northArm j) (westArm j)) := by
    fin_cases j <;> rfl
  let d := A.motion (hTap use e l).port.owns
  change A.localAt c (.inr ⟨hTap use e l,i⟩) '' (describe Q k (.inr ⟨hTap use e l,i⟩)).cornerSet s = _
  rw [eq]
  apply Set.image_congr
  intro x hx
  rw [← eq] at hx
  rw [localAt,A.twig (hTap use e l) i fx _ hx]
  change d.go ((sitePost z l j.val).placeAt x) - c = _
  rw [post_arm s,arm_motion]

theorem hinge_at (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge)
    (left : Parallel (A.motion z.left).go) (i : HingeIndex) :
    let c := (A.motion z.left).go (firstTip s z)
    let d := A.motion z.right
    A.area c (hFace use e i) =
      hingeFace s ((Lock.delta s)^2) (A.gap z c) d.u d.v
        (A.localAt c (hPlate use e true 8)) (A.localAt c (hPlate use e false 8)) i := by
  rcases i with ((_ | _)|(_ | _))|j|j
  · have a := A.tip_at use e true ((A.motion z.left).go (firstTip s z))
    simp only [hTap,Port.owns,ite_true,top,sub_self,Motion.direct left,tang,normv] at a
    exact a
  · have a := A.tip_at use e false ((A.motion z.left).go (firstTip s z))
    simp only [hTap,Port.owns,Bool.false_eq_true,ite_false,top,Motion.vec_e,Motion.vec_n,tang,normv] at a
    exact a
  · rfl
  · rfl
  · have a := A.arm_at use e true ((A.motion z.left).go (firstTip s z)) j
    simp only [hTap,Port.owns,ite_true,top,sub_self,Motion.direct left,tang,normv] at a
    exact a
  · have a := A.arm_at use e false ((A.motion z.left).go (firstTip s z)) j
    simp only [hTap,Port.owns,Bool.false_eq_true,ite_false,top,Motion.vec_e,Motion.vec_n,tang,normv] at a
    exact a

theorem hinge_read (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge)
    (left : Parallel (A.motion z.left).go) :
    let c := (A.motion z.left).go (firstTip s z)
    let d := A.motion z.right
    let f := A.localAt c (hPlate use e true 8)
    let g := A.localAt c (hPlate use e false 8)
    Rig s ((Lock.delta s)^2) (A.gap z c) d.u d.v (f E) f g := by
  let c := (A.motion z.left).go (firstTip s z)
  let d := A.motion z.right
  let f := A.localAt c (hPlate use e true 8)
  let g := A.localAt c (hPlate use e false 8)
  let faces := hingeFace s ((Lock.delta s)^2) (A.gap z c) d.u d.v f g
  have sep : Pairwise (fun i j => Apart (faces i) (faces j)) := by
    intro i j ne
    change Apart (hingeFace _ _ _ _ _ _ _ i) (hingeFace _ _ _ _ _ _ _ j)
    rw [← A.hinge_at use e left,← A.hinge_at use e left]
    exact A.away _ _ _ (fun h => ne (hFace_inj use e h))
  have two (i j : TipIndex) (ne : i ≠ j) :=
    sep (i := .inl i) (j := .inl j) (fun h => ne (Sum.inl.inj h))
  have a := A.link_marked use e true c
  have b := A.link_marked use e false c
  have r : ((A.motion (hTap use e true).port.owns).go (top s z true)-c) = 0 := sub_self c
  rw [r] at a
  refine ⟨⟨d.basis,a,b,two (.inl true) (.inl false) (by decide),
      two (.inl true) (.inr true) (by decide),two (.inl true) (.inr false) (by decide),
      two (.inr false) (.inr true) (by decide),two (.inr true) (.inl false) (by decide),
      two (.inr false) (.inl false) (by decide)⟩,?_,?_,?_,?_⟩
  · intro i j ne
    exact sep (i := .inr (.inl i)) (j := .inr (.inl j)) (by simp [ne])
  · intro i j ne
    exact sep (i := .inr (.inr i)) (j := .inr (.inr j)) (by simp [ne])
  · intro i j
    exact sep (i := .inr (.inr i)) (j := .inr (.inl j)) (by simp)
  · intro B hb i
    obtain ⟨j,rfl⟩ : ∃ j : TipIndex, B = faces (.inl j) := by
      simp only [centralFaces,Set.mem_insert_iff,Set.mem_singleton_iff] at hb
      rcases hb with rfl|rfl|rfl|rfl
      · exact ⟨.inl true,rfl⟩
      · exact ⟨.inl false,rfl⟩
      · exact ⟨.inr true,rfl⟩
      · exact ⟨.inr false,rfl⟩
    exact ⟨sep (i := .inl j) (j := .inr (.inl i)) (by simp),
      sep (i := .inr (.inr i)) (j := .inl j) (by simp)⟩

end Scene
end VertexDecision.Trace.Build
