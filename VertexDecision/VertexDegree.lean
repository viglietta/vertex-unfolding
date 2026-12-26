import VertexDecision.MeshDegree

noncomputable section
namespace VertexDecision
open Flare
open scoped Classical

theorem neighbors {V F : Type} [Fintype V] [Fintype F] {face : F → V3 → Prop}
    {pos : V → V3} {inc : F → V → Prop} {adj : V → V → Prop}
    (S : PolyhedralSphere face pos inc adj) (x : V) :
    Flags.mass (adj x) = Flags.mass (fun f => inc f x) := by
  let q (y : V) (f : F) := adj x y ∧ inc f x ∧ inc f y
  have a : Flags.size q = Flags.mass (adj x)*2 := by
    apply Flags.twice _ _ _ (fun _ _ e => e.1)
    intro y e
    simpa [q,e] using S.closed x y e
  have b : Flags.size (fun f y => q y f) = Flags.mass (fun f => inc f x)*2 := by
    apply Flags.twice _ _ _ (fun _ _ e => e.2.1)
    intro f e
    simpa [q,e] using S.twoSides x f e
  rw [Flags.flip] at a
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (a.symm.trans b)

namespace Walls
variable {V F W B U : Type} {σ : W ≃ W}
    (D : Deck σ V F) (C : Base σ B U)

theorem Deck.top_bound (x : V) : Few (fun w => D.top w x) 2 := by
  by_cases h : ∃ w, x = D.ridge w
  · obtain ⟨w,rfl⟩ := h
    apply Few.two w (σ.symm w)
    intro u g
    rcases (D.support u w).mp g with e|e
    · exact .inl e.symm
    · exact .inr (σ.eq_symm_apply.mpr e.symm)
  · apply Few.weaken (n:=1) _ (by decide)
    apply Few.one
    intro u v a b
    by_contra m
    exact h (D.same u v x m a b)

theorem base_degree_bound
    (upper : ∀ x, Few (fun f => D.inc f x) 162)
    (lower : ∀ b, Few (fun u => C.plate u b) 2)
    (walls : ∀ b, Few (fun w => feet σ C.floor w b) 16)
    (v : Vertex V B) : Few (fun f => uses D C f v) 164 := by
  cases v with
  | inl x =>
    apply Few.split (n:=162) (m:=0+2)
    · exact upper x
    · exact Few.split (Few.none (fun _ e => e)) (D.top_bound x)
  | inr b =>
    apply Few.weaken (n:=0+(2+16)) _ (by decide)
    exact Few.split (Few.none (fun _ e => e)) (Few.split (lower b) (walls b))

end Walls

namespace Cap.Pins
open Outline
set_option synthInstance.maxSize 16384

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    (A : Pins U K R) {r : A.Tile} (sel : Nonroot r → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)

local notation "usage" =>
  A.plan.shellUses A.plates.special sel order chart A.foundation A.tile_count
local notation "adj" =>
  A.plan.shellEdge A.plates.special sel order chart A.foundation A.tile_count

theorem incident_bound (h : ∀ u, Flags.mass (A.plates.uses u) ≤ 18)
    (v : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel) :
    Few (fun f => usage f v) 164 := by
  have a := A.plates.base_visits A.visible h
  have k := Walls.base_degree_bound
    (A.plan.deck A.plates.special sel order chart A.tile_count A.foundation) A.foundation
    (A.plan.upper_degree A.plates.special sel order chart a)
    A.plates.plate_visits (A.plates.band_visits A.plan A.ordered) v
  exact k.inject (shellEquiv A.plates.special sel).symm (fun _ g => g)
    (fun _ _ _ _ e => (shellEquiv A.plates.special sel).symm.injective e)

theorem degree_bound (h : ∀ u, Flags.mass (A.plates.uses u) ≤ 18)
    {p : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel → V3}
    (good : A.plan.Installed A.plates.special sel order A.foundation A.tile_count chart p)
    (v : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel) :
    Flags.mass (adj v) ≤ 164 := by
  rw [neighbors (A.generated sel order chart good) v]
  exact Few.mass.mp (A.incident_bound sel order chart h v)

end Cap.Pins
end VertexDecision
