import VertexDecision.Seats

noncomputable section
namespace VertexDecision.Cap.Outline
open scoped Classical
set_option maxHeartbeats 400000

variable {V T P : Type} {r : T}
    (L : Outline V T P) (special : P) (rim : Bool → P → Fin 3)
    (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool)
    (which : Ordinary P sel → Row → Bool → Bool)

def sectorTag (s : Side T) : Ordinary P sel :=
  ⟨.inl s,by rintro ⟨_|_,e⟩ <;> cases e⟩

def need (s : Side T) := order (sectorTag sel s)

def secondSeat (i : Raw T P) : Bool :=
  if i ∈ Set.range (chosen sel) then false else true

private theorem assignedTwice (k : Row) (b a : Bool)
    (e : assign (k,b) = .inl (a,true)) : a = true :=
  (by decide : ∀ k : Row, ∀ b a, assign (k,b) = .inl (a,true) → a = true) k b a e

theorem usedTwice {x : TaskOf P sel} {i : Raw T P} {b : Bool}
    (e : route sel order which x = .inl (.inl (i,b,true))) :
    secondSeat sel i = true ∧ (∀ s, i = .inl s → b = !need sel order s) := by
  rcases x with ⟨j,t⟩|⟨t,p⟩|⟨⟨k,t⟩,u⟩
  · cases e
  · cases e
  rw [route] at e
  generalize a : assign (k,t) = w at e
  rcases w with ⟨l,d⟩|q
  · simp only [Sum.inl.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    rw [assignedTwice _ _ _ a]
    refine ⟨by simp [secondSeat,u.property],?_⟩
    intro s h
    have eq : u = sectorTag sel s := Subtype.ext h
    rw [eq]
    simp [need]
  cases e

def tickets (i : Raw T P) (extra : Bool) : Finset (Option (Raw T P × Bool)) :=
  if extra then {some (i,false),some (i,true)} else {some (i,false)}

theorem tickets_card (i : Raw T P) (b : Bool) : (tickets i b).card = 1 + b.toNat := by
  cases b <;> simp [tickets]

theorem tickets_mem (i : Raw T P) (b c : Bool) (h : c = true → b = true) :
    some (i,c) ∈ tickets i b := by
  cases b <;> cases c <;> simp_all [tickets]

def capacity (s : Side T) :=
  5 + (need sel order s).toNat + (!need sel order (turn s)).toNat +
    (secondSeat sel (L.extra special s)).toNat

def supply (s : Side T) :=
  tickets (P:=P) (.inl s) (need sel order s) ∪
  tickets (.inl (turn s)) (!need sel order (turn s)) ∪
  tickets (.inr (.inl s)) true ∪
  tickets (L.extra special s) (secondSeat sel (L.extra special s))

theorem supply_card (s : Side T) :
    (L.supply special sel order s).card ≤ L.capacity special sel order s := by
  unfold supply capacity
  refine (Finset.card_union_le ..).trans ?_
  have h := Nat.add_le_add_left (Finset.card_union_le
    (tickets (P:=P) (.inl s) (need sel order s) ∪
      tickets (.inl (turn s)) (!need sel order (turn s)))
    (tickets (.inr (.inl s)) true)) 0
  have t := Finset.card_union_le (tickets (P:=P) (.inl s) (need sel order s))
      (tickets (.inl (turn s)) (!need sel order (turn s)))
  simp only [zero_add,tickets_card,Bool.toNat_true] at h t ⊢
  omega

end VertexDecision.Cap.Outline
