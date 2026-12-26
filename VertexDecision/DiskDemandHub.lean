import VertexDecision.DiskDemand

noncomputable section
namespace VertexDecision.Cap.Outline
open scoped Classical
set_option maxHeartbeats 400000

variable {V T P : Type} {r : T}
    (L : Outline V T P) (special : P) (rim : Bool → P → Fin 3)
    (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool)
    (which : Ordinary P sel → Row → Bool → Bool)

theorem supply_hits (s : Side T) (x : TaskOf P sel) (t : Ticket T P)
    (used : route sel order which x = .inl t) (pos : L.atRim special rim t = hub s) :
    code t ∈ L.supply special sel order s := by
  rcases t with ⟨i,b,c⟩|⟨b,p⟩
  · have m := L.table special rim (.inl (i,b,c))
    rw [pos,desk] at m
    change some (i,c) ∈ ((L.guide special (hub s) ×ˢ (Finset.univ : Finset Bool)).image some) at m
    rw [guide_hub] at m
    simp at m
    unfold supply
    simp only [Finset.mem_union, code]
    rcases m with rfl|rfl|rfl|rfl
    · left; left; left
      apply tickets_mem
      intro e
      subst c
      have h := (usedTwice sel order which used).2 s rfl
      cases b
      · simpa using h.symm
      exact (turn_ne (prev s) (by simpa using (hub_inj pos).symm)).elim
    · left; left; right
      apply tickets_mem
      intro e
      subst c
      have h := (usedTwice sel order which used).2 (turn s) rfl
      cases b
      · exact (turn_ne s (hub_inj pos)).elim
      exact h.symm
    · exact Or.inl (Or.inr (tickets_mem _ _ _ (fun _ => rfl)))
    · exact Or.inr (tickets_mem _ _ _ (fun e => (usedTwice sel order which (e ▸ used)).1))
  exact (hub_slot s b p _ pos.symm).elim


def demand (z : Address P sel) : ℕ :=
  match z.2 with
  | .inl (.inl (.inl (.inl t))) => L.capacity special sel order (z.1,t)
  | .inl (.inl _) => 5
  | _ => 2

theorem demand_cap (z : Address P sel) : L.demand special sel order z ≤ 8 := by
  rcases z with ⟨k,(((t|p)|p)|q)|q⟩ <;> try exact (by decide : 5 ≤ 8)
  all_goals try exact (by decide : 2 ≤ 8)
  change L.capacity special sel order (k,t) ≤ 8
  unfold capacity
  generalize need sel order (k,t) = x
  generalize need sel order (turn (k,t)) = y
  generalize secondSeat sel (L.extra special (k,t)) = z
  cases x <;> cases y <;> cases z <;> decide

theorem demand_wall (p : P) :
    let s := L.wall (some p)
    L.demand special sel order (s.1,along (interior s.2)) ≤ 7 := by
  change L.capacity special sel order (L.wall (some p)) ≤ 7
  unfold capacity
  rw [extra_wall]
  have h : start special (some p) ∈ Set.range (chosen sel) := ⟨.inr p,rfl⟩
  rw [secondSeat,if_pos h]
  generalize need sel order (L.wall (some p)) = x
  generalize need sel order (turn (L.wall (some p))) = y
  cases x <;> cases y <;> decide

private theorem charge (s : Side T) : L.capacity special sel order s ≤
    6 + (need sel order s).toNat + (!need sel order (turn s)).toNat := by
  unfold capacity
  generalize secondSeat sel (L.extra special s) = b
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem demand_sum (d : Disk T P (Ordinary P sel)) :
    let n := fun i => L.demand special sel order (i,d)
    n 0 + n 1 + n 2 ≤ 21 := by
  rcases d with (((t|p)|p)|q)|q
  · change L.capacity special sel order (0,t) + L.capacity special sel order (1,t) +
      L.capacity special sel order (2,t) ≤ 21
    have h := Nat.add_le_add (Nat.add_le_add (L.charge special sel order (0,t))
      (L.charge special sel order (1,t))) (L.charge special sel order (2,t))
    refine h.trans ?_
    change 6 + (need sel order (0,t)).toNat + (!need sel order (1,t)).toNat +
      (6 + (need sel order (1,t)).toNat + (!need sel order (2,t)).toNat) +
      (6 + (need sel order (2,t)).toNat + (!need sel order (0,t)).toNat) ≤ 21
    generalize need sel order (0,t) = a
    generalize need sel order (1,t) = b
    generalize need sel order (2,t) = c
    cases a <;> cases b <;> cases c <;> decide
  all_goals first | exact (by decide : 5 + 5 + 5 ≤ 21) | exact (by decide : 2 + 2 + 2 ≤ 21)

end VertexDecision.Cap.Outline
