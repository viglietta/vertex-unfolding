import VertexDecision.PinSurface
import VertexDecision.LowerFlags

noncomputable section
namespace VertexDecision.Cap.Pins
open Outline Flare
open scoped Classical

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 400000

theorem face_total {U E D : Type} [Fintype U] [Fintype E] [Fintype D]
    (q : Fintype.card E + 1 = Fintype.card D) :
    Fintype.card (Shell.All U E D DiskMap.Panel) =
      Fintype.card U + 57*Fintype.card D := by
  simp only [Shell.All,Face,Shell.Core,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option,DiskMap.count.1]
  omega

theorem vertices_total {L D B : Type} [Fintype L] [Fintype D] [Fintype B] :
    Fintype.card (((L ⊕ Fin 3 × D) ⊕ D × Option (Fin 28)) ⊕ B) =
      Fintype.card L + 32*Fintype.card D + Fintype.card B := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  omega

private theorem card_both {A B : Type} [Fintype A] [Fintype B] {a b c : ℕ}
    (h : Fintype.card A = a + b*Fintype.card B + c) :
    Nat.card A = a + b*Nat.card B + c := by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,h]

theorem selection_total {T P U : Type} [Fintype T] [Fintype P] [Fintype U] {r : T}
    (sel : Nonroot r → Fin 3) :
    Nat.card (IndexF U P sel) = Fintype.card U + 57*Nat.card (UnitDisk P sel) :=
  card_both (c:=0) (face_total (E:=SurfaceE P sel) (D:=UnitDisk P sel) (U:=U)
    (card_edge (r:=r) (P:=P) (C:=Ordinary P sel)))

theorem points_total {T P L B : Type} [Fintype T] [Fintype P] [Fintype L] [Fintype B] {r : T}
    (sel : Nonroot r → Fin 3) :
    Nat.card (SurfaceV L P B sel) =
      Fintype.card L + 32*Nat.card (UnitDisk P sel) + Fintype.card B :=
  card_both (vertices_total (L:=L) (D:=UnitDisk P sel) (B:=B))

private theorem disk_of_counts {T P C : Type} [Fintype T] [Fintype P] [Fintype C] {r : T}
    {n : ℕ} (a : Fintype.card P + 1 = n) (b : Fintype.card T + 2 = n)
    (cells : Fintype.card C + Fintype.card (Join r P) =
      6 * Fintype.card T + 3 * (2 * Fintype.card P)) :
    Nat.card (Disk T P C) + 74 = 53*n := by
  rw [Nat.card_eq_fintype_card,card_disk]
  have := ordinary_count cells
  omega

section
attribute [-instance] Fintype.decidableMemRangeFintype

theorem disk_total {T P : Type} [Fintype T] [Fintype P] {r : T}
    (sel : Nonroot r → Fin 3) {n : ℕ} (a : Fintype.card P + 1 = n) (b : Fintype.card T + 2 = n) :
    Nat.card (UnitDisk P sel) + 74 = 53*n :=
  disk_of_counts a b (partition sel)
end

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)

omit [Fintype K] in
theorem mass_bound {n : ℕ} (h : ∀ u, Flags.mass (A.plates.uses u) ≤ n) :
    Fintype.card R ≤ n * Fintype.card U := by
  rw [← A.plates.plate_flags,Flags.index]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun u _ => h u)).trans
  simp [Nat.mul_comm]

abbrev FinalFaces {r : A.Tile} (sel : Nonroot r → Fin 3) := IndexF U A.WallIndex sel

abbrev FinalVertices {r : A.Tile} (sel : Nonroot r → Fin 3) :=
  SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel

variable {r : A.Tile} (sel : Nonroot r → Fin 3)

theorem disks_size :
    Nat.card (UnitDisk A.WallIndex sel) + 74 = 212*Fintype.card R := by
  have e : Fintype.card A.WallIndex + 1 = Fintype.card R*4 := by
    rw [← Fintype.card_option]
    exact A.plates.wall_count
  rw [disk_total sel e A.exposed_count]
  ring

theorem faces_exact :
    Fintype.card (A.FinalFaces sel) + 4218 = Fintype.card U + 12084*Fintype.card R := by
  have d := A.disks_size sel
  rw [← Nat.card_eq_fintype_card]
  unfold FinalFaces
  rw [selection_total]
  omega

theorem vertices_exact :
    Fintype.card (A.FinalVertices sel) + Fintype.card U + 2367 = 6789*Fintype.card R := by
  have d := A.disks_size sel
  have b := A.bottom_count
  rw [← Nat.card_eq_fintype_card]
  unfold FinalVertices
  rw [points_total]
  have q : Fintype.card (Low (R:=R)) = Fintype.card R * 4 := by
    unfold Low Plates.Belt
    rw [Fintype.card_prod,Fintype.card_fin]
  rw [q]
  omega

theorem output_bound (h : ∀ u, Flags.mass (A.plates.uses u) ≤ 18) :
    Fintype.card (A.FinalFaces sel) ≤ 217513*Fintype.card U ∧
    Fintype.card (A.FinalVertices sel) ≤ 122201*Fintype.card U := by
  have := A.mass_bound h
  have := A.faces_exact sel
  have := A.vertices_exact sel
  omega

end VertexDecision.Cap.Pins
