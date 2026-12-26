import VertexDecision.BarIndex

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ} {z : Slot} {b : Bool}

namespace Scene
variable (A : Scene Q s k)

def barBase (A : Scene Q s k) (z : Slot) := baseB z true + A.atShift z.left

theorem bank_placed (tiny : Tiny s) (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b))
    (l : Bool) (i : Bank) (c : V2) :
    A.area c (composite use e l (bankNo l i)) =
      bank s (baseB z l + (A.atShift (bTap use e l).port.owns-c)) (!l) i := by
  let p := bTap use e l
  let t : Branch p.kind p.left := .inr (bankNo l i)
  have frame := A.parallel tiny (Port.support p.use)
  have area : A.area c (composite use e l (bankNo l i)) =
      offsetBy (A.atShift p.port.owns-c)
        ((bankAt z l i).placeAt '' (Head.desc (p.rise k) p.skew p.dev.long (bankNo l i)).cornerSet s) := by
    rw [offsetBy,Set.image_image]
    apply Set.image_congr
    intro x hx
    change A.draw (.inr ⟨p,t⟩) x - c = _
    rw [A.twig p t (bank_fixed l i) _ hx,frame]
    change (bankAt z l i).placeAt x+A.atShift p.port.owns-c =
        A.atShift p.port.owns-c+(bankAt z l i).placeAt x
    abel
  rw [area,bank_profile,←seat_move]
  cases i with
  | inl w => rw [jaw_map]; rfl
  | inr i => rw [seat_map]; rfl

theorem bank_at (tiny : Tiny s) (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b))
    (i : BarIndex) :
    let c := A.barBase z
    let d := A.atShift z.right - A.atShift z.left
    A.area c (bFace use e i) =
      barFace s ((Lock.delta s)^2) (Lock.delta s) d.1 d.2
        (A.localAt c (bFace use e (.inl true))) (A.localAt c (bFace use e (.inl false))) i := by
  rcases i with (_|_)|j|j
  · rfl
  · rfl
  · have h := A.bank_placed tiny use e true j (A.barBase z)
    rw [show baseB z true + (A.atShift (bTap use e true).port.owns-A.barBase z) = 0 by
      change baseB z true + (A.atShift z.left-(baseB z true+A.atShift z.left)) = 0
      abel] at h
    exact h
  · have h := A.bank_placed tiny use e false j (A.barBase z)
    rw [show baseB z false + (A.atShift (bTap use e false).port.owns-A.barBase z) =
        hub (A.atShift z.right-A.atShift z.left).1 (A.atShift z.right-A.atShift z.left).2 by
      change baseB z false + (A.atShift z.right-A.barBase z) = _
      apply Prod.ext <;> simp [baseB,barBase,hub] <;> ring] at h
    exact h

theorem foot_pin (tiny : Tiny s) (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b)) :
    A.draw (bFace use e (.inl true)) 0 = A.barBase z := by
  let p := bTap use e true
  let t : Branch p.kind p.left := .inr (bankNo true (.inl true))
  have h : A.draw (.inr ⟨p,t⟩) (0,15/2) = A.draw (bFace use e (.inl true)) 0 :=
    A.pin (.inr (.inl ⟨p,.inr (barNo true)⟩))
  have x : (0,15/2) ∈ Lock.Plate.corners (station s true (.jaw false true)) := by
    simp [Lock.Plate.corners,station,front,tip]
  rw [←h,A.twig p t (bank_fixed true (.inl true)) _ x,A.parallel tiny (Port.support p.use)]
  change (bankAt z true (.inl true)).placeAt (0,15/2)+A.atShift z.left =
    baseB z true+A.atShift z.left
  rw [jaw_map]
  congr 1
  apply Prod.ext <;> norm_num [jawPose,stand,world,place,E,N]

theorem bar_station (tiny : Tiny s) (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b)) :
    let c := A.barBase z
    let d := A.atShift z.right - A.atShift z.left
    BarStation s ((Lock.delta s)^2) (Lock.delta s) (if b then s^4 else 0) d.1 d.2
      (A.localAt c (bFace use e (.inl true))) (A.localAt c (bFace use e (.inl false))) := by
  let c := A.barBase z
  let d := A.atShift z.right - A.atShift z.left
  let f := A.localAt c (bFace use e (.inl true))
  let g := A.localAt c (bFace use e (.inl false))
  let faces := barFace s ((Lock.delta s)^2) (Lock.delta s) d.1 d.2 f g
  have sep : Pairwise (fun i j => Apart (faces i) (faces j)) := by
    intro i j ne
    change Apart (barFace _ _ _ _ _ _ _ i) (barFace _ _ _ _ _ _ _ j)
    rw [← A.bank_at tiny use e,← A.bank_at tiny use e]
    exact A.away _ _ _ (fun h => ne (bFace_inj use e h))
  have foot : Plank ((Lock.delta s)^2) (if b then s^4 else 0) f := by
    refine ⟨by unfold f; rw [localAt,A.foot_pin tiny use e]; exact sub_self _,?_⟩
    intro x hx y hy
    unfold f
    rw [localAt,localAt,sub_sub_sub_cancel_right]
    exact A.isometry _ _ hx _ hy
  have pendant : EndCap (Lock.delta s) (f E) g := by
    have h : A.draw (bFace use e (.inl true)) E = A.draw (bFace use e (.inl false)) 0 :=
      A.pin (.inr (.inl ⟨bTap use e true,.inr (barNo false)⟩))
    refine ⟨congrArg (·-c) h.symm,?_⟩
    intro x hx y hy
    unfold g
    rw [localAt,localAt,sub_sub_sub_cancel_right]
    exact A.isometry _ _ hx _ hy
  refine ⟨foot,pendant,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j ne
    exact sep (i := .inr (.inl i)) (j := .inr (.inl j)) (by simp [ne])
  · intro i j ne
    exact sep (i := .inr (.inr i)) (j := .inr (.inr j)) (by simp [ne])
  · intro i j
    exact sep (i := .inr (.inl i)) (j := .inr (.inr j)) (by simp)
  · intro i
    exact sep (i := .inl true) (j := .inr (.inl i)) (by simp)
  · intro i
    exact sep (i := .inl true) (j := .inr (.inr i)) (by simp)
  · intro i
    exact sep (i := .inr (.inl i)) (j := .inl false) (by simp)
  · intro i
    exact sep (i := .inl false) (j := .inr (.inr i)) (by simp)
  · exact sep (i := .inl true) (j := .inl false) (by simp)

end Scene
end VertexDecision.Trace.Build
