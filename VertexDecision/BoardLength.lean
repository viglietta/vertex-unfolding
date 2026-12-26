import VertexDecision.BoardListing
import VertexDecision.GridLength

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Cap Tilt VertexDecision.Array Scan
open scoped Classical
set_option synthInstance.maxSize 16384

variable {m n : ℕ} (Q : Fin m → Equation (Fin n))

theorem marks_bound :
    (marks Q).data.length ≤ 8*panelBudget (n+3*m) := by
  unfold marks labelsAt
  apply (Listing.filter_bound _ _).trans
  rw [Listing.prod_length,Listing.prod_length,Listing.bool_length]
  change (pieces Q).data.length * (4*2) ≤ _
  exact (Nat.mul_le_mul_right _ (pieces_bound Q)).trans_eq (Nat.mul_comm _ 8)

theorem panels_bound :
    (panelList Q).data.length ≤ 9*panelBudget (n+3*m) := by
  rw [panelList,Listing.sum_length]
  have t : (pieces Q).data.length ≤ panelBudget (n+3*m) := pieces_bound Q
  exact (Nat.add_le_add t (marks_bound Q)).trans_eq (by ring)

theorem arms_bound :
    (armList Q).data.length ≤ 10*panelBudget (n+3*m) := by
  rw [armList,Listing.sum_length]
  have t : (edges Q).data.length ≤ 2*panelBudget (n+3*m) :=
    (edges_bound Q).trans (by
      unfold panelBudget slotCount
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide))
  exact (Nat.add_le_add t (marks_bound Q)).trans_eq (by ring)

theorem flags_bound :
    (flagList Q).data.length ≤ 162*panelBudget (n+3*m) := by
  unfold flagList
  refine (Listing.sigma_bound _ _ (b := 18) ?_).trans
    ((Nat.mul_le_mul_right _ (panels_bound Q)).trans_eq (by ring))
  intro i
  change (List.attach _).length ≤ 18
  rw [List.length_attach]
  exact sheet_bound fixedS (boards Q).valid i

end VertexDecision.Trace.Build
