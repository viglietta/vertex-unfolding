import VertexDecision.UniversalKit

noncomputable section
namespace VertexDecision.Universal.Lattice
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

abbrev StationPart {Q : Fin m → Equation (Fin n)} (p : Address Q) := Pieces p.val.dev
abbrev Parts (Q : Fin m → Equation (Fin n)) := Σ p : Address Q, StationPart p

def insertAt (p : Address Q) : StationPart p ↪ Parts Q :=
  ⟨Sigma.mk p,by intro i j h; exact eq_of_heq (Sigma.mk.inj h).2⟩

def jobs (Q : Fin m → Equation (Fin n)) := faces (Address Q)

theorem jobs_all (p : Address Q) : p ∈ jobs Q := by simp [jobs,faces]

def pinset (u : ℤ) (hu : 0 < u) (p : Address Q) :=
  (blockAt u hu p).data.pins.map (Pin.map (insertAt p))

def seamset (u : ℤ) (hu : 0 < u) (p : Address Q) :=
  (blockAt u hu p).data.welds.map (fun w => (insertAt p w.1,insertAt p w.2))

def layoutData (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) : Board (Parts Q) where
  corners j := (blockAt u hu j.1).data.corners j.2
  pins := (jobs Q).flatMap (pinset u hu)
  welds := (jobs Q).flatMap (seamset u hu)

theorem address_count (Q : Fin m → Equation (Fin n)) :
    Fintype.card (Address Q) ≤ 6*((n+3*m+1)*((n+3*m+1)*8)) := by
  let tag (p : Address Q) := (p.val.addr.1,p.val.addr.2.1,p.val.addr.2.2.1,p.val.addr.2.2.2.1)
  have inj : Function.Injective tag := by
    intro p q h
    apply Subtype.ext
    apply Tap.addr_inj
    simp only [tag,Prod.mk.injEq] at h
    have eq : p.val.addr.2.2.2.2 = q.val.addr.2.2.2.2 := p.property.trans q.property.symm
    exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2 eq)))
  exact (Fintype.card_le_of_injective tag inj).trans (by simp [Fintype.card_prod])

def capacity (L : ℕ) := 6*((L+1)*((L+1)*8))

theorem amount (Q : Fin m → Equation (Fin n)) :
    Fintype.card (Parts Q) ≤ 80 * capacity (n+3*m) := by
  unfold Parts
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Address Q, 80 := Finset.sum_le_sum fun p _ => station_card p.val.dev
    _ = 80 * Fintype.card (Address Q) := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (address_count Q)

theorem limits (p : Address Q) :
    let W := (blockAt u hu p).data
    W.pins.length ≤ 78 ∧ W.welds.length ≤ 76 ∧ (∀ j, (W.corners j).length ≤ 7) ∧
      ∀ q ∈ W.pins, q.left ∈ W.corners q.src ∧ q.right ∈ W.corners q.dst :=
  station_size _ hu _ _ _

theorem layouts (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    let D := layoutData u hu Q
    D.pins.length ≤ 78 * capacity (n+3*m) ∧ D.welds.length ≤ 76 * capacity (n+3*m) ∧
      (∀ j, (D.corners j).length ≤ 7) ∧
      ∀ q ∈ D.pins, q.left ∈ D.corners q.src ∧ q.right ∈ D.corners q.dst := by
  have bound {β : Type} (f : Address Q → List β) (k : ℕ) (h : ∀ p, (f p).length ≤ k) :
      ((jobs Q).flatMap f).length ≤ k * capacity (n+3*m) := by
    have len (l : List (Address Q)) : (l.flatMap f).length ≤ k*l.length := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
        exact (Nat.add_le_add (h x) ih).trans_eq (Nat.add_comm _ _)
    apply (len _).trans
    apply Nat.mul_le_mul_left
    simpa only [jobs,faces,Finset.length_toList,Finset.card_univ,capacity] using address_count Q
  refine ⟨bound (pinset u hu) 78 ?_,bound (seamset u hu) 76 ?_,
    fun j => (limits (hu:=hu) j.1).2.2.1 j.2,?_⟩
  · intro p
    rw [pinset,List.length_map]
    exact (limits p).1
  · intro p
    rw [seamset,List.length_map]
    exact (limits p).2.1
  intro q hq
  obtain ⟨p,_,e⟩ := List.mem_flatMap.mp hq
  obtain ⟨l,t,rfl⟩ := List.mem_map.mp e
  exact (limits (hu:=hu) p).2.2.2 _ t

end VertexDecision.Universal.Lattice
