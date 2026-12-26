import VertexDecision.AtlasNames

noncomputable section
namespace VertexDecision.Trace.Build.Atlas
open Scan VertexDecision.Array

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 480000
set_option Elab.async false

variable {n m : ℕ} (Q : Fin m → Equation (Fin n))
local notation "U" => Skeleton.Panels (boards Q)
local notation "E" => Skeleton.Arm (boards Q)
local notation "R" => Kit.Flag (printKit Q)

open scoped Classical

def indexPair (x : R) := (ident Q x.1,key Q x)

theorem pair_inj : Function.Injective (indexPair Q) :=
  fun x y e => (address Q x y).mp (Prod.mk.inj e)

theorem form_map (u : U) :
    (atlas.corners (label Q u)).map (ident Q u,·) =
      (((printKit Q).list u).attach.map (Sigma.mk u)).map (indexPair Q) := by
  change ((shelf (shape.symm (shape (model Q u)))).map _) = _
  rw [shape.symm_apply_apply]
  unfold shelf
  erw [List.map_map,List.map_map]
  apply List.ext_getElem
  · erw [List.length_map,List.length_attach,model_ok,List.length_map,List.length_attach]
  intro i h t
  repeat' erw [List.getElem_map]
  refine Prod.ext rfl (congrArg code (Subtype.ext ?_))
  simp only [part,token,List.getElem_attach,model_ok]
  erw [List.getElem_attach]

theorem all_codes (d : Tokens) :
    flagCodes Q d atlas = (flagList Q).data.map (indexPair Q) := by
  rw [flagCodes,roster_ok]
  dsimp only [graph,flagList,Listing.sigma,Build.cornersAt]
  rw [List.map_flatMap,List.flatMap_map]
  exact List.flatMap_congr (fun u _ => form_map Q u)

theorem flag_ids (d : Tokens) :
    (points Q d atlas).rows = (flagList Q).data.map (fun x => (indexPair Q x,(flagId Q x).val)) := by
  rw [points,all_codes]
  exact numbered _ _ (pair_inj Q)

theorem flag_find (d : Tokens) (x : R) :
    (points Q d atlas).order.idxOf (indexPair Q x) = (flagId Q x).val := by
  rw [points,all_codes]
  exact label_index _ _ (pair_inj Q) x

end VertexDecision.Trace.Build.Atlas
