import VertexDecision.DiskDemandHub

noncomputable section
namespace VertexDecision.Cap.Outline
open scoped Classical
set_option maxHeartbeats 400000

variable {V T P : Type} {r : T}
    (L : Outline V T P) (special : P) (rim : Bool → P → Fin 3)
    (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool)
    (which : Ordinary P sel → Row → Bool → Bool)

def planPool (z : High T P) : Finset (Option (Raw T P × Bool)) :=
  match z.2 with
  | .inl (.inl t) => L.supply special sel order (z.1,t)
  | _ => L.desk special z

theorem pool_card (z : High T P) : (L.planPool special sel order z).card ≤
    L.demand special sel order (z.1,along z.2) := by
  have f (b : Bool) (p : P) (i : Fin 3) :
      ((L.guide special (slot b p i) ×ˢ (Finset.univ : Finset Bool)).image some).card + 1 ≤ 5 := by
    rw [Finset.card_image_of_injective _ (fun _ _ => Option.some.inj),Finset.card_product]
    have h := L.slot_budget special b p i
    simp
    omega
  rcases z with ⟨k,(t|p)|p⟩
  · exact L.supply_card special sel order (k,t)
  · exact (Finset.card_insert_le ..).trans (f false p k)
  exact (Finset.card_insert_le ..).trans (f true p k)

theorem pool_hit (x : TaskOf P sel) (t : Ticket T P)
    (used : route sel order which x = .inl t) :
    code t ∈ L.planPool special sel order (L.atRim special rim t) := by
  generalize h : L.atRim special rim t = z
  have a := L.table special rim t
  rw [h] at a
  rcases z with ⟨i,(v|p)|p⟩
  · exact L.supply_hits special rim sel order which (i,v) x t used h
  · exact a
  exact a

def ticketNumber (t : Ticket T P) : ℕ :=
  let z := L.atRim special rim t
  if h : code t ∈ L.planPool special sel order z then
    (Fintype.equivFin ↥(L.planPool special sel order z) ⟨code t,h⟩).val
  else 0

def seatNumber : Seat T P (Ordinary P sel) → ℕ
  | .inl t => L.ticketNumber special rim sel order t
  | .inr (_,_,b,_) => b.toNat

theorem seat_lt (x : TaskOf P sel) :
    L.seatNumber special rim sel order (route sel order which x) <
      L.demand special sel order (L.visit special rim sel order which x) := by
  unfold visit
  generalize h : route sel order which x = e
  rcases e with t|⟨k,i,b,j⟩
  · rw [seatNumber,ticketNumber]
    dsimp only
    rw [dite_eq_left (L.pool_hit special rim sel order which x t h)]
    refine lt_of_lt_of_le (Fin.isLt _) ?_
    rw [Fintype.card_coe]
    exact L.pool_card special sel order (L.atRim special rim t)
  have a : L.demand special sel order (j,Patch.tag k i) = 2 := by
    rcases (by decide : ∀ j : Row, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) k with rfl|rfl|rfl|rfl|rfl <;> rfl
  change b.toNat < L.demand special sel order (j,Patch.tag k i)
  rw [a]
  cases b <;> decide

private theorem recover {x y : TaskOf P sel} {t u : Ticket T P}
    (hx : route sel order which x = .inl t) (hy : route sel order which y = .inl u)
    (pos : L.atRim special rim t = L.atRim special rim u)
    (n : L.ticketNumber special rim sel order t = L.ticketNumber special rim sel order u) :
    t = u := by
  apply L.code_inj special rim _ pos
  have m := L.pool_hit special rim sel order which x t hx
  have k := L.pool_hit special rim sel order which y u hy
  unfold ticketNumber at n
  dsimp only at n
  rw [dite_eq_left m,dite_eq_left k] at n
  generalize L.atRim special rim t = a at m n pos
  generalize L.atRim special rim u = b at k n pos
  subst b
  exact congrArg Subtype.val ((Fintype.equivFin ↥(L.planPool special sel order a)).injective (Fin.ext n))


theorem request_number :
    Function.Injective (fun x : TaskOf P sel => (L.visit special rim sel order which x,
      L.seatNumber special rim sel order (route sel order which x))) := by
  intro x y eq
  apply route_injective sel order which
  dsimp only [visit] at eq
  generalize hx : route sel order which x = a at eq ⊢
  generalize hy : route sel order which y = bb at eq ⊢
  obtain ⟨p,n⟩ := Prod.mk.inj eq
  rcases a with t|⟨k,i,b,j⟩ <;> rcases bb with u|⟨l,q,c,m⟩
  · have same : L.atRim special rim t = L.atRim special rim u := by
      simp [location,along] at p
      exact Prod.ext p.1 p.2
    exact congrArg Sum.inl (L.recover special rim sel order which hx hy same n)
  · exact (Patch.tag_disjoint l q _ (congrArg Prod.snd p.symm)).elim
  · exact (Patch.tag_disjoint k i _ (congrArg Prod.snd p)).elim
  have loc : (j,Patch.tag k i) = (m,Patch.tag (P:=P) (D:=T) l q) := p
  obtain ⟨rfl,d⟩ := Prod.mk.inj loc
  obtain ⟨rfl,rfl⟩ := Patch.tag_inj d
  have e : b = c := by change b.toNat = c.toNat at n; cases b <;> cases c <;> exact (by first | rfl | contradiction)
  rw [e]

end VertexDecision.Cap.Outline
