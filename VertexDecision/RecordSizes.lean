import VertexDecision.RecordClock

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Outline
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option Elab.async false

namespace Listing
variable {T P C : Type}

theorem sum_size (a : Listing T) (b : Listing P) :
    (a.sum b).data.length = a.data.length+b.data.length := by simp [sum]

theorem prod_size (a : Listing T) (b : Listing P) :
    (a.prod b).data.length = a.data.length*b.data.length := by
  dsimp only [prod]
  induction a.data with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,ih,add_comm]

theorem asOption_size (a : Listing T) :
    a.asOption.data.length = a.data.length+1 := by simp [asOption]

theorem filter_size (a : Listing T) (p : T → Prop) [DecidablePred p] :
    (a.filter p).data.length ≤ a.data.length := List.length_filterMap_le _ _

theorem disks_size (a : Listing T) (b : Listing P) (c : Listing C) :
    (disks a b c).data.length = a.data.length + 2*b.data.length + 5*c.data.length := by
  simp only [disks,sum_size]
  omega

theorem unique_size [DecidableEq T] (a : Listing T) : a.unique.length ≤ a.data.length :=
  (List.dedup_sublist _).length_le

end Listing

namespace RoofSet
variable {T P : Type} (l : RoofSet T P) [DecidableEq T] [DecidableEq P]
    {j : T} (sel : Nonroot j → Fin 3)

omit [DecidableEq T] [DecidableEq P] in
theorem raw_size :
    l.raw.data.length = 6*l.tiles.data.length+6*l.labels.data.length := by
  have e : (Listing.fin 3).data.length = 3 := by simp [Listing.fin]
  have b : Listing.bool.data.length = 2 := rfl
  simp only [raw,Listing.sum_size,Listing.prod_size,e,b]
  omega

omit [DecidableEq P] in
theorem joins_size (j : T) :
    (l.joins j).data.length ≤ l.tiles.data.length+l.labels.data.length := by
  rw [joins,Listing.sum_size]
  exact Nat.add_le_add (Listing.filter_size _ _) le_rfl

theorem ordinary_size : (l.ordinary sel).data.length ≤ l.raw.data.length :=
  List.length_filterMap_le _ _

end RoofSet

variable {U K R : Type} [DecidableEq R] [DecidableEq U] [Fintype R]
    (A : Pins U K R) (es : List K) (all : ∀ i, i ∈ es)
    (r : R ≃ Fin (Fintype.card R)) {j : A.Tile} (sel : Nonroot j → Fin 3)

local notation "pool" => roofSet A es all r
local notation "N" => Fintype.card R

theorem source_tiles : (pool).tiles.data.length ≤ 6*N :=
  tiles_size A es all r

theorem source_labels : (pool).labels.data.length ≤ 4*N :=
  (List.length_filterMap_le _ _).trans_eq (walls_size A r)

theorem source_raw : (pool).raw.data.length ≤ 60*N := by
  rw [RoofSet.raw_size]
  have a := source_tiles A es all r
  have b := source_labels A es all r
  omega

theorem unit_size : (unitList pool sel).data.length ≤ 314*N := by
  rw [unitList,Listing.disks_size]
  have a := source_tiles A es all r
  have b := source_labels A es all r
  have c := ((pool).ordinary_size sel).trans (source_raw A es all r)
  omega

theorem edge_size : (edgeList pool sel).data.length ≤ 314*N := by
  rw [edgeList,Listing.disks_size]
  have a := ((pool).tiles.filter_size (fun x => x ≠ j)).trans (source_tiles A es all r)
  have b := source_labels A es all r
  have c := ((pool).ordinary_size sel).trans (source_raw A es all r)
  omega

theorem vertices_size : (coreVertices A es all r sel).data.length ≤ 947*N := by
  rw [coreVertices,Listing.vertices,Listing.sum_size,Listing.sum_size,Listing.prod_size]
  change (pairs r 4).length + 3*(unitList pool sel).data.length +
    (bottoms A es all r).length ≤ _
  rw [pairs_size]
  have a := unit_size A es all r sel
  have b := bottoms_size A es all r
  omega

theorem base_size : (baseRows A es all r sel).data.length ≤ 315*N + 1 := by
  rw [baseRows,Listing.faces,Listing.sum_size,Listing.asOption_size]
  simp only [owners,List.length_map,order_size]
  have a := edge_size A es all r sel
  omega

end VertexDecision.Scan
