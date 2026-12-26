import VertexDecision.DiskCoreRoof

noncomputable section
namespace VertexDecision.Cap.Pins
open Outline
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)
    (special : A.WallIndex) {r : A.Tile} (sel : Nonroot r → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)

local notation "usage" => A.strip.shellUses special sel order chart A.stripBase A.tile_count

theorem strip_core_bottom (b : A.Bottom) :
    Few (fun f => usage (.inl f) (.inr b)) 18 := by
  let D := A.strip.deck special sel order chart A.tile_count A.stripBase
  have q : Few (fun f => Walls.uses D A.stripBase f (.inr b)) 18 := by
    change Few _ (0+(2+16))
    exact Few.split (Few.none (fun _ e => e)) (Few.split (A.plates.plate_visits b)
      (A.plates.band_visits A.strip A.strip_order b))
  exact q.inject (fun f => (shellEquiv special sel).symm (.inl f)) (fun _ g => g)
    (fun _ _ _ _ e => Sum.inl.inj ((shellEquiv special sel).symm.injective e))

theorem strip_core_low (v : Low (R:=R)) :
    Few (fun f => usage (.inl f) (.inl (.inl (.inl v)))) 27 :=
  (A.strip_low_incident special sel order chart v).inject Sum.inl (fun _ g => g)
    (fun _ _ _ _ e => Sum.inl.inj e)

theorem strip_core_high (i : Fin 3) (d : UnitDisk A.WallIndex sel) :
    let x : Vertex (Low (R:=R)) A.WallIndex sel := .inr (i,d)
    ((∃ p, Patch.corner (.inr (hub (A.strip.wall (some p)))) = x) ∧
        Few (fun f => usage (.inl f) (.inl (.inl x))) 17) ∨
      Few (fun f => usage (.inl f) (.inl (.inl x))) 14 :=
  A.strip.core_high special sel order chart A.stripBase A.tile_count i d

theorem strip_core_old (z : High A.Tile A.WallIndex) :
    let x : Vertex (Low (R:=R)) A.WallIndex sel := Patch.corner (.inr z)
    ((∃ p, z = hub (A.strip.wall (some p))) ∧
        Few (fun f => usage (.inl f) (.inl (.inl x))) 17) ∨
      Few (fun f => usage (.inl f) (.inl (.inl x))) 14 := by
  rcases A.strip_core_high special sel order chart z.1 (Cap.along z.2) with ⟨⟨p,e⟩,q⟩|q
  · change Patch.corner (.inr (hub (A.strip.wall (some p)))) =
      (Patch.corner (.inr z) : Vertex (Low (R:=R)) A.WallIndex sel) at e
    exact .inl ⟨⟨p,(Sum.inr.inj (Patch.corner_injective e)).symm⟩,q⟩
  exact .inr q

end VertexDecision.Cap.Pins
