import VertexDecision.UniversalWireJacks
import VertexDecision.UniversalOutlet

noncomputable section
namespace VertexDecision.Universal.Wire
open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (LeadsOf station)
open scoped Classical

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

abbrev Sheet (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  Frame u hu Q ⊕ Lattice.Parts Q

def points (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) : Sheet u hu Q → List XY :=
  Sum.elim (frame u hu Q).corners (stockAt u hu)

theorem keep (i : Sheet u hu Q) :
    ∀ x ∈ (route u hu Q).board.corners i, x ∈ points u hu Q i := by
  rcases i with i|j
  · exact fun _ h => h
  exact fun _ h => List.mem_append_left _ h

theorem pins (p : Pin (Sheet u hu Q)) (h : p ∈ (route u hu Q).board.pins) :
    p.left ∈ points u hu Q p.src ∧ p.right ∈ points u hu Q p.dst := by
  rcases List.mem_append.mp h with a|b
  · rcases List.mem_append.mp a with f|g
    · obtain ⟨q,k,rfl⟩ := List.mem_map.mp f
      exact Outlet.marked q k
    obtain ⟨q,k,rfl⟩ := List.mem_map.mp g
    obtain ⟨x,y⟩ := (Lattice.layouts _ hu Q).2.2.2 q k
    exact ⟨keep _ _ x,keep _ _ y⟩
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp b
  exact ⟨Outlet.site_mark l,retained l⟩

theorem stock_size (u : ℤ) (hu : 0 < u) (z : Slot) (i : Fin 8) (d : Device)
    (k : Lattice.Pieces d) : (stock u hu z i d k).length ≤ 7 := by
  have a := (Lattice.station_size u hu z i d).2.2.1 k
  cases d with
  | hinge =>
    change Lattice.Member at k
    cases k <;> simp [stock,station,Lattice.Member.block,Lattice.Member.keep,extra]
  | check t => simpa only [stock,extra,List.append_nil] using a
  | bar t => simpa only [stock,extra,List.append_nil] using a

theorem arity (i : Sheet u hu Q) : (points u hu Q i).length ≤ 7 := by
  rcases i with i|j
  · exact Outlet.arity i
  exact stock_size u hu _ _ _ j.2

theorem width (i : Sheet u hu Q) : ((route u hu Q).board.corners i).length ≤ 7 := by
  rcases i with i|j
  · exact Outlet.arity i
  exact (Lattice.layouts u hu Q).2.2.1 j

def maximum (L : ℕ) := (2*L*(L+1)+1)*2591999999 + 312*Lattice.capacity L

theorem sites (Q : Fin m → Equation (Fin n)) :
    Fintype.card (Site Q) ≤ 114*Lattice.capacity (n+3*m) := by
  unfold Site
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Tap Q, 57 := by
      apply Finset.sum_le_sum
      intro p _
      rw [Fintype.card_fin]
      cases p.kind <;> decide
    _ = 57 * Fintype.card (Tap Q) := by simp [mul_comm]
    _ ≤ _ := by
      apply (Nat.mul_le_mul_left 57 (Tap.count Q)).trans
      unfold Lattice.capacity
      exact le_of_eq (by ring)

theorem leads (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    Fintype.card (LeadsOf u hu Q) ≤ 4*Lattice.capacity (n+3*m) := by
  have four (z : Slot) (i : Fin 8) (d : Device) :
      (station u hu z i d).first.length + (station u hu z i d).last.length ≤ 4 := by
    cases d <;> first | exact show 1 + 1 ≤ 4 by decide | exact show 2 + 2 ≤ 4 by decide
  unfold LeadsOf
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Lattice.Address Q, 4 := by
      apply Finset.sum_le_sum
      intro p _
      simp only [Lattice.Leads,Fintype.card_sum,Fintype.card_fin]
      exact four p.val.port.slot p.val.port.num p.val.dev
    _ = 4 * Fintype.card (Lattice.Address Q) := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 4 (Lattice.address_count Q)

theorem count_all (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    Fintype.card (Sheet u hu Q) ≤ maximum (n+3*m) := by
  have b : Fintype.card (Backbone Q) ≤ _ := Trunk.capacity (n+3*m)
  have a := sites Q
  have c := leads u hu Q
  have d := Lattice.amount Q
  simp only [maximum,Sheet,Frame,Extra,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at b ⊢
  omega

end VertexDecision.Universal.Wire
