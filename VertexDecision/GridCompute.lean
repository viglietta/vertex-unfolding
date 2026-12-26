import VertexDecision.PinCompute
import VertexDecision.PricedTune
import Mathlib.Logic.Equiv.Fin.Basic

namespace VertexDecision.Scan
open Flare Cap Cap.Pins Cap.Pins.Parameters Tilt

variable {U K R : Type} (A : Pins U K R) [Fintype U] [Fintype R]

def radius (u : ℕ) (C : R → P2) : ℚ :=
  1 + (u:ℚ)*(1 + ∑ i, ∑ j, (((C i).1-(C j).1)*((C i).1-(C j).1) +
                            ((C i).2-(C j).2)*((C i).2-(C j).2)))

theorem radius_eq (C : R → P2) : (radius (Fintype.card U) C:ℝ) = A.radius (real2 ∘ C) := by
  simp [radius,Pins.radius,Pins.stride,real2,sq2,dot2]

def numbering (r : R ≃ Fin (Fintype.card R)) : Plates.Belt R ≃ Fin (4*Fintype.card R) :=
  ((Equiv.prodComm R (Fin 4)).trans (Equiv.prodCongr (Equiv.refl _) r)).trans finProdFinEquiv

def order [Fintype K] (k : K ≃ Fin (Fintype.card K)) : List K :=
  (List.finRange _).map k.symm

variable [Fintype K]

theorem order_all (k : K ≃ Fin (Fintype.card K)) (i : K) : i ∈ order k :=
  List.mem_map.mpr ⟨k i,List.mem_finRange _,k.symm_apply_apply i⟩

theorem order_size (k : K ≃ Fin (Fintype.card K)) : (order k).length = Fintype.card K := by
  simp [order]

open scoped Classical
set_option synthInstance.maxSize 16384

private theorem normalize_card {I : Type} {i l : Fintype I} :
    @Fintype.card I i = @Fintype.card I l := by rw [Subsingleton.elim i l]

private theorem core_size {T P : Type} [Fintype T] [Fintype P] {r : T}
    (sel : Nonroot r → Fin 3) (a : Fintype.card T + 2 = Fintype.card (Option P))
    (m : ℕ) (c : Fintype.card T + 2 = m*4) :
    Fintype.card (Shell.Core U (Outline.SurfaceE P sel)) = Fintype.card U + 212*m - 74 := by
  rw [Fintype.card_option] at a
  obtain ⟨_,_,_,d,_⟩ := reduced_cap (P := P) sel a.symm rfl
  have t := card_edge (r := r) (P := P) (C := Ordinary P sel)
  unfold Shell.Core Outline.SurfaceE
  rw [Fintype.card_sum,Fintype.card_option,t]
  rw [c] at d
  have h : Fintype.card (Disk T P (Ordinary P sel)) + 74 = 53*(m*4) :=
    (congrArg (·+74) normalize_card).trans d
  omega

theorem count {j : A.Tile} (sel : Nonroot j → Fin 3) :
    Fintype.card (Shell.Core U (Outline.SurfaceE A.WallIndex sel)) =
      Fintype.card U + 212*Fintype.card R - 74 := by
  have v := core_size (P := A.WallIndex) (U := U) sel A.tile_count _ A.exposed_count
  exact normalize_card.trans v

end VertexDecision.Scan
