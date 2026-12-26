import VertexDecision.FreeSide
import VertexDecision.DiskShortEulerCount

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection Variants FrameRecover
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 165000

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)
    {r : A.Tile} (sel : Nonroot r → Fin 3)

private theorem convert_counts {X Y D : Type} {i : Fintype X} {j : Fintype Y} {k : Fintype D} {n : ℕ}
    (h : @Fintype.card X i + n * @Fintype.card D k = @Fintype.card Y j) :
    Nat.card X + n * Nat.card D = Nat.card Y := by
  let := i
  let := j
  let := k
  rwa [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

private theorem as_nat {X : Type} {i : Fintype X} {a b : ℕ}
    (h : @Fintype.card X i + a = b) : Nat.card X + a = b := by
  rwa [@Nat.card_eq_fintype_card X i]

private theorem plus_as_nat {X : Type} {i : Fintype X} {u a b : ℕ}
    (h : @Fintype.card X i + u + a = b) : Nat.card X + u + a = b := by
  rwa [@Nat.card_eq_fintype_card X i]

private theorem from_nat {X Y : Type} {i : Fintype X} {j : Fintype Y} {u a b : ℕ}
    (h : Nat.card X + 3330 = u + a ∧ Nat.card Y + u + 1923 = b) :
    @Fintype.card X i + 3330 = u + a ∧ @Fintype.card Y j + u + 1923 = b := by
  rwa [@Nat.card_eq_fintype_card X i,@Nat.card_eq_fintype_card Y j] at h

private theorem sizes {f v u r d x y : ℕ} (a : f + 4218 = u + 12084*r)
    (b : v + u + 2367 = 6789*r) (c : d + 74 = 212*r)
    (e : x + 12*d = f) (h : y + 6*d = v) :
    x + 3330 = u + 9540*r ∧ y + u + 1923 = 5517*r := by omega

private theorem total {x y u r : ℕ} (a : x + 3330 = u + 9540*r)
    (b : y + u + 1923 = 5517*r) : x + y + 5253 = 15057*r := by omega

theorem short_counts :
    Fintype.card (ShortF U A.WallIndex sel) + 3330 = Fintype.card U + 9540 * Fintype.card R ∧
    Fintype.card (ShortV (Low (R:=R)) A.WallIndex A.Bottom sel) +
      Fintype.card U + 1923 = 5517 * Fintype.card R := by
  have f := A.faces_exact sel
  have v := A.vertices_exact sel
  have d := A.disks_size sel
  have df := convert_counts (short_faces_delta (U:=U) (P:=A.WallIndex) sel)
  have dv := convert_counts (short_vertices_delta (V:=Low (R:=R)) (B:=A.Bottom) (P:=A.WallIndex) sel)
  apply from_nat
  exact sizes (as_nat f) (plus_as_nat v) d df dv

theorem short_total :
    Fintype.card (ShortF U A.WallIndex sel) +
      Fintype.card (ShortV (Low (R:=R)) A.WallIndex A.Bottom sel) + 5253 =
        15057 * Fintype.card R := by
  obtain ⟨a,b⟩ := A.short_counts sel
  exact total a b

end
end VertexDecision.Cap.Pins
