import VertexDecision.FreeSide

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
    (h : Nat.card X + 3922 = u + a ∧ Nat.card Y + u + 2219 = b) :
    @Fintype.card X i + 3922 = u + a ∧ @Fintype.card Y j + u + 2219 = b := by
  rwa [@Nat.card_eq_fintype_card X i,@Nat.card_eq_fintype_card Y j] at h

private theorem sizes {f v u r d x y : ℕ} (a : f + 4218 = u + 12084*r)
    (b : v + u + 2367 = 6789*r) (c : d + 74 = 212*r)
    (e : x + 4*d = f) (h : y + 2*d = v) :
    x + 3922 = u + 11236*r ∧ y + u + 2219 = 6365*r := by omega

private theorem total {x y u r : ℕ} (a : x + 3922 = u + 11236*r)
    (b : y + u + 2219 = 6365*r) : x + y + 6141 = 17601*r := by omega

theorem trim_counts :
    Fintype.card (TrimF U A.WallIndex sel) + 3922 = Fintype.card U + 11236 * Fintype.card R ∧
    Fintype.card (TrimV (Low (R:=R)) A.WallIndex A.Bottom sel) +
      Fintype.card U + 2219 = 6365 * Fintype.card R := by
  have f := A.faces_exact sel
  have v := A.vertices_exact sel
  have d := A.disks_size sel
  have df := convert_counts (trim_faces_delta (U:=U) (P:=A.WallIndex) sel)
  have dv := convert_counts (trim_vertices_delta (V:=Low (R:=R)) (B:=A.Bottom) (P:=A.WallIndex) sel)
  apply from_nat
  exact sizes (as_nat f) (plus_as_nat v) d df dv

theorem trim_total :
    Fintype.card (TrimF U A.WallIndex sel) +
      Fintype.card (TrimV (Low (R:=R)) A.WallIndex A.Bottom sel) + 6141 =
        17601 * Fintype.card R := by
  obtain ⟨a,b⟩ := A.trim_counts sel
  exact total a b

end
end VertexDecision.Cap.Pins
