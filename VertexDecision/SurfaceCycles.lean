import VertexDecision.WallCycles
import VertexDecision.PieceCycles
import VertexDecision.PlateCycles
import VertexDecision.DiskCyclesSocket
import VertexDecision.DiskSphere
import VertexDecision.SurfaceEuler

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Walls
open scoped Classical

set_option synthInstance.maxSize 4096
variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)
variable [Fintype P] [Fintype T] (C : Walls.Base L.perm B U)
variable (count : Fintype.card T + 2 = Fintype.card (Option P))
variable (sides : ∀ u, Circuit (C.plate u) (sole C))

local notation "A" => L.deck special sel order chart count C
local notation "E" => Walls.edge A C
local notation "live" => Walls.uses A C

theorem upper_piece_circuit (f : Piece P sel) :
    Circuit (live (.inl (.inl f))) E := by
  have up : Circuit (L.allUses special sel order chart (.inl f))
      (L.allEdges special sel order chart) := by
    rcases f with j|⟨k,c⟩
    · exact L.join_circuit special sel order chart j
    · exact L.cell_circuit special sel order chart c k
  apply up.map Sum.inl Sum.inl_injective _ (fun _ _ => Iff.rfl)
  rintro (x|x)
  · exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨y,h,e⟩ => (Sum.inl.inj e) ▸ h⟩
  · exact ⟨fun h => False.elim h,fun ⟨_,_,e⟩ => by cases e⟩

include sides in
theorem lower_piece_circuit (u : U) :
    Circuit (live (Walls.plate u)) E := by
  apply (sides u).map Sum.inr Sum.inr_injective _ (fun _ _ => Iff.rfl)
  rintro (x|x)
  · exact ⟨fun h => False.elim h,fun ⟨_,_,e⟩ => by cases e⟩
  · exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨y,h,e⟩ => (Sum.inr.inj e) ▸ h⟩

local notation "Use" => L.shellUses special sel order chart C count
local notation "Adj" => L.shellEdge special sel order chart C count

include sides in
theorem face_cycle (f : IndexF U P sel) : Circuit (Use f) Adj := by
  rcases f with f|⟨d,g⟩
  · unfold shellUses
    generalize e : (shellEquiv special sel).symm (Sum.inl f) = w
    rcases w with (p|⟨d,g⟩)|u|w
    · exact L.upper_piece_circuit special sel order chart C count p
    · exact (old_index special sel f d g e).elim
    · exact L.lower_piece_circuit special sel order chart C count sides u
    · exact L.wall_circuit special sel order chart C count w
  · refine (DiskMap.circuit g).map (onDisk sel chart d) ?_
      (L.shell_added special sel order chart C count d g) ?_
    · intro i j e
      exact (Glue.disjoint_places _ (mount_disjoint sel chart) (Sum.inl.inj e)).2
    · intro i j
      exact ⟨L.disk_edges special sel order chart C count d i j,fun e => .inr ⟨d,i,j,e,rfl,rfl⟩⟩

variable [Fintype V] [Fintype B] [Fintype U]

include sides in
theorem assembled {p : SurfaceV V P B sel → V3}
    (allLow : Function.Surjective (L.base ∘ L.wall)) (allFloor : Function.Surjective C.floor)
    (plate : Flags.size C.plate + 1 = Fintype.card B + Fintype.card U)
    (bottom : Flags.size (Walls.feet L.perm C.floor) =
      Fintype.card (Option P) + Flags.size C.plate)
    (h : L.Installed special sel order C count chart p) :
    PolyhedralSphere (L.shellFace special sel order chart C count p) p Use Adj := by
  have cycle := L.face_cycle special sel order chart C count sides
  have two := fun x f => (cycle f).two x
  exact h.sphere allLow allFloor (fun f => (cycle f).occupied) two
    (fun f => (cycle f).boundary) (L.euler special sel order chart C count allLow plate bottom two)

end VertexDecision.Cap.Outline

namespace VertexDecision.Cap.Pins
open Outline Flare
open scoped Classical
set_option synthInstance.maxSize 4096

variable {V T U K R : Type} {r : T}
variable [Fintype R] [Fintype T] [Fintype K] [Fintype V] [Fintype U]
variable (A : Pins U K R)

theorem sphereFintype {X F : Type} {v w : Fintype X} {f g : Fintype F}
    {face : F → V3 → Prop} {pos : X → V3} {inc : F → X → Prop} {adj : X → X → Prop}
    (h : @PolyhedralSphere X F v f face pos inc adj) :
    @PolyhedralSphere X F w g face pos inc adj := by
  rwa [Subsingleton.elim w v,Subsingleton.elim g f]

theorem sphere
    (L : Outline V T A.plates.Label)
    (agree : ∀ w, L.succ w = A.plates.walk w)
    (sel : Nonroot r → Fin 3)
    (order : Ordinary A.plates.Label sel → Bool)
    (chart : Chart A.plates.Label sel)
    (count : Fintype.card T + 2 = Fintype.card (Option A.plates.Label))
    (allLow : Function.Surjective (L.base ∘ L.wall))
    {p : SurfaceV V A.plates.Label A.Bottom sel → V3}
    (h : L.Installed A.plates.special sel order (A.plates.bands L agree) count chart p) :
    let C := A.plates.bands L agree
    let s := A.plates.special
    PolyhedralSphere (L.shellFace s sel order chart C count p) p
      (L.shellUses s sel order chart C count) (L.shellEdge s sel order chart C count) := by
  have k := A.plates.plate_flags
  have bottom := (A.plates.feet_count L agree).trans
    (congrArg (Nat.add (Fintype.card (Option A.plates.Label))) k.symm)
  have total := (congrArg (fun m => m + 1) k).trans A.bottom_count.symm
  have assembled := L.assembled A.plates.special sel order chart (A.plates.bands L agree) count
    (A.plates.base_circuit L agree) allLow (A.plates.floor_onto L agree A.point_onto) total bottom h
  exact sphereFintype assembled

end VertexDecision.Cap.Pins
