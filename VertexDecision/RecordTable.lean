import VertexDecision.RecordFaces

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Outline Cap.Plates DiskSection
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

section
open scoped Classical
variable {U K R : Type} [Fintype R] (A : Pins U K R)

noncomputable abbrev ordWalls : Fintype A.WallIndex := inferInstance

end

variable {U K R : Type} [DecidableEq R] [DecidableEq U] [Fintype R]
    (A : Pins U K R) (es : List K) (all : ∀ i, i ∈ es)
    (r : R ≃ Fin (Fintype.card R)) {j : A.Tile} (sel : Nonroot j → Fin 3)
    (ord : Ordinary A.WallIndex sel → Bool) (G : Links A.Tile (Nonroot j))

abbrev diskEq {T P C : Type} [DecidableEq T] [DecidableEq P] [DecidableEq C] :
    DecidableEq (Disk T P C) := inferInstance

local instance diskDE : DecidableEq (UnitDisk A.WallIndex sel) := diskEq
local instance edgeDE : DecidableEq (SurfaceE A.WallIndex sel) := diskEq

def lowRow (u : U) :=
  ((order r).filter (fun x => decide (A.owner x = u))).map (bottom A es all)

theorem lowRow_ok (u : U) (x : A.Bottom) :
    x ∈ lowRow A es all r u ↔ A.foundation.plate u x := by
  change _ ↔ A.plates.uses u x
  simp only [lowRow,List.mem_map,List.mem_filter,order_all,true_and,decide_eq_true_eq,
    bottom_eq,Plates.uses]
  rfl

def owners : Listing U :=
  ⟨(order r).map A.owner,by
    intro u
    apply List.mem_map.mpr
    have p := A.tree.1 (A.owner A.root) u
    induction p with
    | refl => exact ⟨_,order_all _ _,rfl⟩
    | tail path step _ =>
      obtain ⟨e,⟨_,rfl⟩|⟨rfl,_⟩⟩ := step
      · exact ⟨_,order_all _ _,A.second e⟩
      · exact ⟨_,order_all _ _,A.first e⟩⟩

local notation "D" => UnitDisk A.WallIndex sel
local notation "V" => CoreV (Belt R) A.WallIndex A.Bottom sel
local notation "F" => CoreF U A.WallIndex sel
local notation "pool" => roofSet A es all r
local notation "key" => outline A es all r

def coreVertices : Listing V :=
  Listing.vertices ⟨pairs r 4,pairs_all r⟩ ⟨bottoms A es all r,bottoms_all A es all r⟩
    (unitList pool sel)

def baseRows : Listing F := Listing.faces (owners A r) (edgeList pool sel)

def cells (f : F) : List V :=
  (cornersAt pool key sel ord (successor A es) (ground A es all)
    (lowRow A es all r) (coreCode sel (special A) f)).dedup

def records (Y : V → Alg.P) (M t : ℚ) (n : ℕ) (rank : D → ℚ) :
    Records (Belt R) A.WallIndex A.Bottom U sel :=
  let net := network pool key sel ord G
  ⟨net,n,(baseRows A es all r sel).unique,cells A es all r sel ord,Y,
    fun d i => .inl (.inr (i,d)),M,net.nodes.length+1,t,rank⟩

set_option Elab.async false
open scoped Classical
attribute [local instance 2000] ordWalls

variable [Fintype U] [Fintype K]
variable (Y : CoreV (Belt R) A.WallIndex A.Bottom sel → Alg.P) (M t : ℚ) (n : ℕ)
    (rank : UnitDisk A.WallIndex sel → ℚ)


theorem records_listed : (records A es all r sel ord G Y M t n rank).Listed
    (A.plan.coreUses A.plates.special sel ord A.foundation A.tile_count) := by
  refine ⟨(baseRows A es all r sel).all_unique,?_,fun _ => List.nodup_dedup _⟩
  intro f x
  change x ∈ cells A es all r sel ord f ↔ _
  rw [cells,List.mem_dedup]
  exact record_face pool sel ord (fits A es all r) (successor_eq A es all)
    A.foundation A.tile_count (ground_eq A es all) (lowRow_ok A es all r) f x

omit [Fintype U] [Fintype K] in
theorem records_slots : ((records A es all r sel ord G Y M t n rank).q:ℝ) = slots D := by
  change ((((network pool key sel ord G).nodes.length:ℚ)+1 : ℚ):ℝ) = _
  rw [(network_complete pool key sel ord G).size]
  simp [slots]

end VertexDecision.Scan
