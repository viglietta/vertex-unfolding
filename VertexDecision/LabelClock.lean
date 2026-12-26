import VertexDecision.RecordSizes

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Outline DiskSection Cap.Patch.Select
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option Elab.async false

section
variable {U V T P B : Type} [DecidableEq T] [DecidableEq P]
    (l : RoofSet T P) (k : InputKey V T P) {j : T} (sel : Nonroot j → Fin 3)
    (ord : Ordinary P sel → Bool) (nxt : Option P → Option P)
    (floor : Option P → B) (base : U → List B)

theorem cornersAt_size (m : ℕ) (h : ∀ u, (base u).length ≤ m) (g : l.labels.data.length ≤ 4*m)
    (f : Code U P sel) : (cornersAt l k sel ord nxt floor base f).length ≤ 24*m+8 := by
  rcases f with u|w|a|⟨i,c⟩
  · rw [cornersAt,List.length_map]
    have t := h u
    omega
  · rw [cornersAt,rimWall,List.length_append,List.length_map]
    have e : (sockets l k.special w).length ≤ 2*(l.labels.data.length*3) := by
      dsimp only [sockets]
      apply (List.length_filter_le _ _).trans_eq
      rw [Listing.prod_size,Listing.prod_size]
      simp [Listing.bool,Listing.fin]
    change 4+_ ≤ _
    omega
  · simp only [cornersAt,List.length_map,patchCorners,List.length_finRange]
    omega
  · simp only [cornersAt,List.length_map,patchCorners]
    have v := (Patch.cycle_simple i).2.2
    omega

end

variable {U K R : Type} [DecidableEq R] [DecidableEq U] [Fintype R]
    (A : Pins U K R) (es : List K) (all : ∀ i, i ∈ es)
    (r : R ≃ Fin (Fintype.card R)) {j : A.Tile} (sel : Nonroot j → Fin 3)
    (ord : Ordinary A.WallIndex sel → Bool)

attribute [local instance] edgeDE diskDE
local notation "pool" => roofSet A es all r
local notation "key" => outline A es all r
local notation "N" => Fintype.card R

def labelSpan :=
  1 + es.length + (order r).length + (pairs r 4).length +
    (pool).tiles.data.length + (pool).labels.data.length + (pool).raw.data.length +
    ((pool).joins j).data.length + ((pool).ordinary sel).data.length +
    (unitList pool sel).data.length + (edgeList pool sel).data.length +
    (coreVertices A es all r sel).data.length + (baseRows A es all r sel).data.length

theorem labelSpan_le : labelSpan A es all r sel ≤ 2048*N + es.length + 2 := by
  have t := source_tiles A es all r
  have p := source_labels A es all r
  have h := source_raw A es all r
  have g := (pool).joins_size j
  have k := (pool).ordinary_size sel
  have u := unit_size A es all r sel
  have e := edge_size A es all r sel
  have v := vertices_size A es all r sel
  have b := base_size A es all r sel
  rw [labelSpan,order_size,pairs_size]
  omega

def rawRow (f : CoreF U A.WallIndex sel) :=
  cornersAt pool key sel ord (successor A es) (ground A es all)
    (lowRow A es all r) (coreCode sel (special A) f)

theorem rawRow_le (f : CoreF U A.WallIndex sel) :
    (rawRow A es all r sel ord f).length ≤ 24*N+8 := by
  apply cornersAt_size _ _ _ _ _ _ _ _ _ (source_labels A es all r)
  intro u
  rw [lowRow,List.length_map]
  exact (List.length_filter_le _ _).trans_eq (order_size r)

def prepareClock :=
  let w := labelSpan A es all r sel
  let c := fun f => (rawRow A es all r sel ord f).length
  16*w^2 + Alg.charge (baseRows A es all r sel).unique
    (fun f => 16*w^2 + (c f+1)^2)

def prepareBudget (r e : ℕ) :=
  let w := 2048*r+e+2
  16*w^2 + (315*r+1)*(16*w^2 + (24*r+8+1)^2)

theorem prepare_mono {r e r' e' : ℕ} (h : r ≤ r') (g : e ≤ e') :
    prepareBudget r e ≤ prepareBudget r' e' := by
  dsimp only [prepareBudget]
  gcongr

theorem prepare_bound :
    prepareClock A es all r sel ord ≤ prepareBudget N es.length := by
  have m := labelSpan_le A es all r sel
  have b := (baseRows A es all r sel).unique_size.trans (base_size A es all r sel)
  dsimp only [prepareClock,prepareBudget]
  apply Nat.add_le_add
  · gcongr
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ b)
  apply Alg.charge_le
  intro f _
  have h := rawRow_le A es all r sel ord f
  gcongr

end VertexDecision.Scan
