import VertexDecision.GridListing

namespace VertexDecision.Scan.Listing
variable {α β : Type}

@[simp] theorem prod_length (l : Listing α) (r : Listing β) :
    (l.prod r).data.length = l.data.length*r.data.length := by
  unfold prod
  dsimp only
  induction l.data with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,ih,Nat.add_comm]

@[simp] theorem sum_length (l : Listing α) (r : Listing β) :
    (l.sum r).data.length = l.data.length+r.data.length := by simp [sum]

@[simp] theorem fin_length (n : ℕ) : (fin n).data.length = n := List.length_finRange
@[simp] theorem bool_length : bool.data.length = 2 := rfl

theorem filter_bound (l : Listing α) (P : α → Prop) [DecidablePred P] :
    (l.filter P).data.length ≤ l.data.length := List.length_filterMap_le _ _

end VertexDecision.Scan.Listing

namespace VertexDecision.Trace.Build
open VertexDecision.Array Scan
variable {m n : ℕ}

def slotCount (L : ℕ) := (L+1)^2

theorem bodies_bound (L : ℕ) : (bodies L).data.length ≤ 2*slotCount L := by
  simp only [bodies,Listing.sum_length,Listing.prod_length,Listing.fin_length,slotCount]
  nlinarith

theorem hinges_bound (L : ℕ) : (hinges L).data.length ≤ 2*slotCount L := by
  simp only [hinges,Listing.sum_length,Listing.prod_length,Listing.fin_length,slotCount]
  nlinarith

theorem taps_bound (Q : Fin m → Equation (Fin n)) :
    (taps Q).data.length ≤ 96*slotCount (n+3*m) := by
  unfold taps
  dsimp only
  apply (List.length_filterMap_le _ _).trans
  simp only [addresses,Listing.prod_length,Listing.fin_length,Listing.bool_length,slotCount]
  exact le_of_eq (by ring)

theorem twigs_bound (Q : Fin m → Equation (Fin n)) :
    (twigs Q).data.length ≤ 4992*slotCount (n+3*m) := by
  refine (Listing.sigma_bound _ _ (b := 52) ?_).trans
    ((Nat.mul_le_mul_right _ (taps_bound Q)).trans_eq (by ring))
  intro p
  simp only [Listing.sum_length,Listing.fin_length]
  cases p.kind <;> cases p.left <;> decide

theorem cells_data (L : ℕ) (v : Node) (d : ℕ) (h : ∀ x, x ∈ cells L designs v d) :
    (Listing.mk (cells L designs v d) h).data.length ≤ 2*d*(2*d) :=
  cells_size L designs v d

theorem squares_bound (L : ℕ) (v : Node) :
    (squares L v).data.length ≤ 36000*36000 := by
  unfold squares
  exact cells_data L v 18000 (fun x => cells_mem L designs v x (carrier_size x.property))

theorem pieces_bound (Q : Fin m → Equation (Fin n)) :
    (pieces Q).data.length ≤ 2592004992*slotCount (n+3*m) := by
  unfold pieces
  rw [Listing.sum_length]
  refine (Nat.add_le_add (Listing.sigma_bound _ _ (b := 36000*36000) ?_) (twigs_bound Q)).trans
    ((Nat.add_le_add (Nat.mul_le_mul_right _ (bodies_bound _)) (le_refl _)).trans_eq (by ring))
  exact fun x => squares_bound (n+3*m) (node x)

theorem edges_bound (Q : Fin m → Equation (Fin n)) :
    (edges Q).data.length ≤ 2592004994*slotCount (n+3*m) := by
  unfold edges
  rw [Listing.sum_length,Listing.sum_length]
  refine (Nat.add_le_add (Listing.sigma_bound _ _ (b := 36000*36000) ?_)
    (Nat.add_le_add (twigs_bound Q) (hinges_bound _))).trans
    ((Nat.add_le_add (Nat.mul_le_mul_right _ (bodies_bound _)) (le_refl _)).trans_eq (by ring))
  exact fun x => (Listing.filter_bound (squares (n+3*m) (node x)) (· ≠ base _ _ _)).trans
    (squares_bound _ _)

end VertexDecision.Trace.Build
