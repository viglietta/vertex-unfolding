import VertexDecision.UpperFlags
import VertexDecision.LowerFlags

noncomputable section
namespace VertexDecision
open scoped Classical
set_option synthInstance.maxSize 4096

namespace Walls

theorem flag_total {W V B F U : Type} {σ : W ≃ W}
    [Fintype W] [Fintype V] [Fintype B] [Fintype U] [Fintype F]
    (A : Deck σ V F) (C : Base σ B U) :
    Flags.size (uses A C) = Flags.size A.inc + (Flags.size C.plate +
      (Flags.size A.top + Flags.size (feet σ C.floor))) := by
  rw [Flags.split,Flags.split (fun i : U ⊕ W => uses A C (.inr i))]
  congr 1
  · rw [Flags.split_right]
    exact (congrArg (Nat.add _) (Flags.none _ (fun _ _ k => k))).trans (Nat.add_zero _)
  · congr 1
    · rw [Flags.split_right]
      exact (congrArg (fun m => m + _) (Flags.none _ (fun _ _ k => k))).trans (Nat.zero_add _)
    · exact Flags.split_right _

end Walls

private theorem total_euler {w b d h u j o p : ℕ}
    (e : h + 1 = b + u) (f : w = p + 1) (g : j + 4 = 2*w)
    (i : o + 14 = 10*w) (k : d + 74 = 53*w) :
    2 * (w + 32*d + b + (u + 57*d)) =
      j*3 + o*36 + d*171 + (h + (w*2 + 4*p + (w+h))) + 4 := by omega

namespace Cap.Outline
open Flare
variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)
variable [Fintype P] [Fintype T] [Fintype V] [Fintype B] [Fintype U]
variable (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))

omit [Fintype V] [Fintype B] in
theorem number_faces :
    Fintype.card (IndexF U P sel) = Fintype.card U + 57 * Fintype.card (UnitDisk P sel) := by
  have h : Fintype.card (SurfaceE P sel) + 1 = Fintype.card (UnitDisk P sel) := card_edge
  change Fintype.card ((U ⊕ Option (SurfaceE P sel)) ⊕ UnitDisk P sel × DiskMap.Panel) = _
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_option,h,Fintype.card_prod,DiskMap.count.1]
  omega

omit [Fintype U] in
theorem number_vertices (allLow : Function.Surjective (L.base ∘ L.wall)) :
    Fintype.card (SurfaceV V P B sel) =
      Fintype.card (Option P) + 32 * Fintype.card (UnitDisk P sel) + Fintype.card B := by
  have low : Fintype.card (Option P) = Fintype.card V :=
    Fintype.card_congr (Equiv.ofBijective _ ⟨L.unique,allLow⟩)
  change Fintype.card (((V ⊕ Fin 3 × UnitDisk P sel) ⊕
    UnitDisk P sel × Option (Fin 28)) ⊕ B) = _
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
  omega

local notation "Use" => L.shellUses special sel order chart C count
local notation "Adj" => L.shellEdge special sel order chart C count

set_option maxHeartbeats 600000 in
theorem euler (allLow : Function.Surjective (L.base ∘ L.wall))
    (plate : Flags.size C.plate + 1 = Fintype.card B + Fintype.card U)
    (bottom : Flags.size (Walls.feet L.perm C.floor) =
      Fintype.card (Option P) + Flags.size C.plate)
    (twoSides : ∀ x f, Use f x → ExactlyTwo (fun y => Adj x y ∧ Use f y)) :
    2 * (Fintype.card (SurfaceV V P B sel) + Fintype.card (IndexF U P sel)) =
      Fintype.card {z : SurfaceV V P B sel × SurfaceV V P B sel // Adj z.1 z.2} + 4 := by
  have closed (x y) (e : Adj x y) : ExactlyTwo (fun f => Use f x ∧ Use f y) := by
    obtain ⟨i,j,n,g⟩ := (L.full_surface special sel order chart C count).2.2.1 x y e
    let φ := shellEquiv (U := U) special sel
    refine ⟨φ i,φ j,φ.injective.ne n,fun f => (g (φ.symm f)).trans ?_⟩
    rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq]
  rw [L.number_vertices (B := B) sel allLow,number_faces,
    Flags.darts _ _ closed twoSides]
  let A := L.deck special sel order chart count C
  have total := (Flags.reindex (Walls.uses A C) (shellEquiv special sel).symm).trans
    (Walls.flag_total A C)
  change Flags.size Use = Flags.size (L.allUses special sel order chart) +
    (Flags.size C.plate + (Flags.size (L.top special sel) +
    Flags.size (Walls.feet L.perm C.floor))) at total
  rw [total,L.upper_count,L.top_count,bottom]
  have opt : Fintype.card (Option P) = Fintype.card P + 1 := Fintype.card_option
  obtain ⟨_,j,o,d,_⟩ := reduced_cap (P := P) sel opt.symm count
  let fix {X : Type} [f : Fintype X] {g : Fintype X} {t n : ℕ}
      (e : @Fintype.card X g + t = n) : @Fintype.card X f + t = n :=
    (congrArg (· + t) (@Fintype.card_congr X X f g (Equiv.refl X))).trans e
  have m : Fintype.card (Ordinary P sel) + 14 = 10 * Fintype.card (Option P) := fix o
  have l : Fintype.card (UnitDisk P sel) + 74 = 53 * Fintype.card (Option P) := fix d
  exact total_euler plate opt j m l

end Cap.Outline
end VertexDecision
