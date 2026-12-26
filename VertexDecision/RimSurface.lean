import VertexDecision.RimAssembly
import VertexDecision.RimDispatch

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection FrameRecover Variants SectorOrder
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 300000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Pt" => TrimV (Low (R:=R)) A.WallIndex A.Bottom c.sel
local notation "Face" => TrimF U A.WallIndex c.sel


local notation "Uses" => A.strip.trimUses A.sideLabel c.sel c.order
local notation "Edge" => A.strip.trimEdge A.sideLabel c.sel c.order

variable {c} {b : Batch (UnitDisk A.WallIndex c.sel)}
    {g : UnitDisk A.WallIndex c.sel → Fin 3} {W : UnitDisk A.WallIndex c.sel → V3}


local notation "ValidFaces" => Uses b.sort A.stripBase A.tile_count g
local notation "J" => Edge b.sort A.stripBase A.tile_count g
local notation "Req" => A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which

variable (c)

def requestFace (i : Disk) (e : Req i) : Face :=
  .inl (Seats.exterior (splitEdge A.sideLabel c.sel) (edgeOf e.val,endOf e.val))

def sideFace (i : Disk) (j : Trim.Index) : Face := .inr (i,Trim.side j)

def UsesRims (u : Face → Pt → Prop) (z : Face → Pt → V2)
    (slots : ∀ i, Req i → Trim.Index) :=
  ∀ x, (∃ f, ∀ i j, RimContact u z x i j → i = f ∨ j = f) ∨
    ∃ d k, x = socket c.sel d k ∧ ∀ i j, RimContact u z x i j →
      ∃ e : Req d, c.rimLabel d e = k ∧
        EitherWay (c.requestFace d e) (c.sideFace d (slots d e)) i j

variable {c}

theorem SortedSeats.prepare (seats : c.SortedSeats b g)
    {dir : Direction ValidFaces J} {frame : Frame Face Pt}
    (faith : Faithful dir frame) {p : Pt → V3}
    (sphere : PolyhedralSphere (FaceOn p ValidFaces) p ValidFaces J) :
    ∃ slots : ∀ i, Req i → Trim.Index,
      (∀ i, Function.Injective (slots i) ∧ ∀ e,
        let j := slots i e
        b.sort i (Trim.orig (g i) j) = c.rimLabel i e ∧
          b.sort i (Trim.orig (g i) (Trim.next j)) = c.rimLabel i e) ∧
      ∀ (z : Face → Pt → V2) (t : StrictTree.Tree Face),
      StrictTree.Metric p ValidFaces z → Up frame z → StrictTree.Exact ValidFaces z t →
      Outline.Follows t → c.UsesRims ValidFaces z slots → JointLayout p ValidFaces J := by
  let left := fun d (e : Req d) =>
    frame.around (.inl (socket c.sel d (c.rimLabel d e))) (c.requestFace d e)
  let right := fun d j =>
    frame.around (.inl (socket c.sel d (b.sort d (Trim.orig (g d) j)))) (c.sideFace d j)
  obtain ⟨f,w⟩ := seats left right
  refine ⟨f,fun i => ⟨(w i).1,(w i).2.1⟩,?_⟩
  intro z t m up ex paths cover
  refine assemble_rim (L:=A.strip) (special:=A.sideLabel) (sel:=c.sel) (order:=c.order) (chart:=b.sort)
    (C:=A.stripBase) (count:=A.tile_count) (g:=g) (sphereFintype sphere) faith m up ex paths (slots:=f)
    (labels:=c.rimLabel) (left:=left) (right:=right) (fun i => (w i).2.2) ?_
  intro x
  rcases cover x with ⟨u,h⟩|⟨d,k,rfl,h⟩
  · left
    refine ⟨frame.around (.inl x) u,fun i j t => ?_⟩
    exact (h i j t).imp (congrArg _) (congrArg _)
  right
  refine ⟨d,k,fun i j t => ?_⟩
  obtain ⟨e,r,pos⟩ := h i j t
  refine ⟨e,r,?_⟩
  dsimp only [left,right]
  rw [((w d).2.1 e).1,r]
  rcases pos with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨congrArg _ a,congrArg _ b⟩
  exact .inr ⟨congrArg _ a,congrArg _ b⟩

end
end VertexDecision.Cap.Pins.StripCore
