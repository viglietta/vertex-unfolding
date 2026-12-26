import VertexDecision.MainPins

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}

namespace Design

variable (D : Design Q s)

theorem region_pad (g : GridPieces (n+3*m)) :
    D.region (.inl g) =
    movedPad (n+3*m) (active Q) (node g.1) s D.F D.W (padAt g) := by
  rw [D.region_fixed (by trivial),movedPad]
  change offsetBy (D.pos (node g.1)) (padFace (n+3*m) (active Q) (node g.1) s (padAt g)) = _
  apply Set.image_congr
  intro x _
  exact (add_comm _ _).trans (parallel D.board (home_used (Q:=Q) (.inl g)) x).symm

theorem region_wire (p : Tap Q) (i : Wire p.kind) :
    D.region (.inr ⟨p,.inl i⟩) = p.port.movedWire p.kind s D.F D.W (Wire.pos i) := by
  have e : (east (poleAt p.port)).unit = p.port.tangent := by
    rw [Port.tangent,←pole_out]
    cases poleAt p.port <;> norm_num [east,Pole.unit,perp,E,N]
  rw [D.region_fixed (by rfl),Port.movedWire]
  have k : (posts Q (.inr ⟨p,.inl i⟩)).placeAt '' (describe Q (s^4) (.inr ⟨p,.inl i⟩)).cornerSet s =
      p.port.wire p.kind s (Wire.pos i) := by
    simp only [posts,setting,Post.placeAt,e,pole_out]
    rfl
  rw [k]
  apply Set.image_congr
  intro x _
  exact (add_comm _ _).trans (parallel D.board (Port.support p.use) x).symm

theorem region_panel (use : z.used (n+3*m)) (e : code Q z a = some (.check t)) (l : Bool) :
    D.region (checkedPlate use e l) = D.tests z a t l := by
  let p : Port := ⟨z,a,l⟩
  let h := if l then 0 else t.rise (s^4)
  rw [D.region_fixed (by rfl)]
  change offsetBy (D.pos p.owns)
    ((Post.offset p.base ⟨(poleAt p).ray 1,flip (poleAt p)⟩).placeAt ''
      Lock.Plate.corners (station s true (.test h t.skew))) = _
  rw [post_test p h]
  change offsetBy (D.pos p.owns)
    (testFace s (center p.base - h • p.outward) (-p.tangent) (-p.outward) h t.skew) = _
  have w : D.pos p.owns + (center p.base - h • p.outward) = p.centerAt D.F D.W - h • p.outward := by
    rw [Port.centerAt,moved,←add_sub_assoc,add_comm (D.pos p.owns)]
    rfl
  rw [offset_test,w]
  cases l <;> rfl

def adjacent (z : Slot) (l : Bool) := if l then (0:V2) else D.gap z

theorem region_tip (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (l : Bool) :
    D.region (hPlate use e l 7) =
    offsetBy (D.originH z) (tetherFace s (D.adjacent z l) (tang l) (normv l)) := by
  rw [D.region_fixed (by rfl)]
  change offsetBy (D.pos (Port.owns ⟨z,3,l⟩)) ((sitePost z l 7).placeAt '' _) = _
  rw [post_tip s]
  unfold offsetBy tetherFace
  rw [Set.image_image,Set.image_image]
  apply Set.image_congr
  intro x _
  simp only [stand,world,←add_assoc,D.head_center,adjacent]

theorem region_arm (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (l : Bool) (j : Arm) :
    D.region (hPlate use e l ⟨j.val,by omega⟩) =
    offsetBy (D.originH z) (arm s (D.adjacent z l) (tang l) (normv l) j) := by
  have fx : solid Q (hPlate use e l ⟨j.val,by omega⟩) := by fin_cases j <;> rfl
  have eq : (describe Q (s^4) (hPlate use e l ⟨j.val,by omega⟩)).cornerSet s =
      Lock.Plate.corners (ordinary s (southArm j) (eastArm j) (northArm j) (westArm j)) := by
    fin_cases j <;> rfl
  rw [D.region_fixed fx,eq]
  change offsetBy (D.pos (Port.owns ⟨z,3,l⟩)) ((sitePost z l j.val).placeAt '' _) = _
  rw [post_arm s]
  unfold offsetBy arm tile
  rw [Set.image_image,Set.image_image]
  apply Set.image_congr
  intro x _
  simp only [keyMap,anchorArm,world,sub_eq_add_neg,←add_assoc,D.head_center,adjacent]

theorem region_hinge (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (j : HingeIndex) :
    D.region (hFace use e j) = D.hinges z j := by
  rw [hinges,Port.unionHinge,Port.drop,D.delta,D.start]
  rcases j with ((_ | _)|(_ | _))|j|j
  · exact D.region_tip use e true
  · exact D.region_tip use e false
  · rw [offsetBy,hingeFace,alignedTip,Set.image_image]; rfl
  · rw [offsetBy,hingeFace,alignedTip,Set.image_image]; rfl
  · exact D.region_arm use e true j
  · exact D.region_arm use e false j

theorem region_bank (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b))
    (l : Bool) (i : Bank) :
    D.region (composite use e l (bankNo l i)) =
    bank s (baseB z l+D.pos (Port.owns ⟨z,0,l⟩)) (!l) i := by
  rw [D.region_fixed (by exact bank_fixed l i),←seat_move]
  let p := bTap use e l
  change offsetBy (D.pos p.port.owns)
    ((bankAt z l i).placeAt '' (Head.desc (p.rise (s^4)) p.skew p.dev.long (bankNo l i)).cornerSet s) = _
  rw [bank_profile]
  cases i with
  | inl w => rw [jaw_map]; rfl
  | inr i => rw [seat_map]; rfl

theorem region_bar (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b)) (j : BarIndex) :
    D.region (bFace use e j) = D.bars z j := by
  rw [bars,Port.unionBar,D.delta,D.start]
  rcases j with (_|_)|j|j
  · rw [offsetBy,barFace,endCap,Set.image_image]; rfl
  · rw [offsetBy,barFace,plank,Set.image_image]; rfl
  · rw [bFace,D.region_bank,barFace,seat_move]
    have k : baseB z true+D.pos (Port.owns ⟨z,0,true⟩) = (0:V2)+(D.atPin z 0+(0,-50)) := by
      simp [baseB,atPin,Port.owns]; abel
    rw [k]; rfl
  · rw [bFace,D.region_bank,barFace,seat_move]
    have k : baseB z false+D.pos (Port.owns ⟨z,0,false⟩) =
        hub (D.diff z).1 (D.diff z).2 + (D.atPin z 0+(0,-50)) := by
      apply Prod.ext <;> simp [baseB,atPin,Port.owns,diff,hub] <;> ring
    rw [k]; rfl

end Design
end VertexDecision.Trace.Build
