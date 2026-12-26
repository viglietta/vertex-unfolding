import VertexDecision.Trunks
import VertexDecision.Ports

namespace VertexDecision.Trace
open Array.Spine

variable {u : ℤ} {L : ℕ}

def Node.used (L : ℕ) : Node → Prop
  | .main i j => i ≤ L ∧ j ≤ L
  | .aux i j => i < L ∧ j < L

def Slot.used (L : ℕ) : Slot → Prop
  | .across i j => i < L ∧ j ≤ L
  | .rise i j => i ≤ L ∧ j < L
  | .upper i j => i+1 < L ∧ j < L
  | .diagonal i j | .lower i j | .link i j => i < L ∧ j < L

theorem endpoints {s : Slot} (h : s.used L) : s.left.used L ∧ s.right.used L := by
  cases s with
  | rise i j => cases i <;> simp [Slot.used,Slot.left,Slot.right,Node.used] at h ⊢ <;> omega
  | _ => simp [Slot.used,Slot.left,Slot.right,Node.used] at h ⊢; omega

def node : Body L → Node
  | .inl (i,j) => .main i.val j.val
  | .inr (i,j) => .aux i.val j.val

def pin : Hinge L → Slot
  | .inl (.inl j) => .rise 0 j.val
  | .inl (.inr (i,j)) => .across i.val j.val
  | .inr (i,j) => .rise (i.val+1) j.val

theorem pin_used (e : Hinge L) : (pin e).used L ∧
    (pin e).left = node ((graph L).left e) ∧ (pin e).right = node ((graph L).right e) := by
  rcases e with (j|⟨i,j⟩)|⟨i,j⟩
  · exact ⟨⟨Nat.zero_le _,j.isLt⟩,rfl,rfl⟩
  · exact ⟨⟨i.isLt,Nat.le_of_lt_succ j.isLt⟩,rfl,rfl⟩
  · exact ⟨⟨i.isLt,j.isLt⟩,rfl,rfl⟩

theorem pin_unique : Function.Injective (pin (L := L)) := by
  rintro ((j|⟨i,j⟩)|⟨i,j⟩) ((b|⟨a,b⟩)|⟨a,b⟩) h <;>
    simp [pin,Fin.val_inj] at h ⊢ <;> assumption

theorem node_unique : Function.Injective (node (L := L)) := by
  rintro (⟨i,j⟩|⟨i,j⟩) (⟨a,b⟩|⟨a,b⟩) h <;> simp [node,Fin.val_inj] at h ⊢ <;> assumption

theorem node_used (v : Node) : v.used L ↔ ∃ a : Body L, node a = v := by
  constructor
  · cases v with
    | main i j =>
      rintro ⟨a,b⟩
      exact ⟨.inl (⟨i,Nat.lt_succ_of_le a⟩,⟨j,Nat.lt_succ_of_le b⟩),rfl⟩
    | aux i j =>
      rintro ⟨a,b⟩
      exact ⟨.inr (⟨i,a⟩,⟨j,b⟩),rfl⟩
  · rintro ⟨⟨i,j⟩|⟨i,j⟩,rfl⟩
    · exact ⟨Nat.le_of_lt_succ i.isLt,Nat.le_of_lt_succ j.isLt⟩
    · exact ⟨i.isLt,j.isLt⟩

theorem Node.box (v : Node) {p : Pt} (h : v.foot u p) :
    -12*u ≤ p.1 - (v.origin u).1 ∧ p.1 - (v.origin u).1 ≤ 12*u ∧
    -20*u ≤ p.2 - (v.origin u).2 ∧ p.2 - (v.origin u).2 ≤ 16*u := by
  have x := abs_le.mp (span v h)
  simp only [Node.origin]
  cases v <;> simp only [Node.foot,regular,wing,middle,branch] at h <;> omega

abbrev Sites (u : ℤ) (v : Node) := {p : Pt // v.foot u p}
abbrev Size (u : ℤ) := Fin (24*u.toNat+1) × Fin (36*u.toNat+1)

def index (v : Node) (p : Sites u v) : Size u :=
  have b := v.box p.property
  (⟨(p.val.1-(v.origin u).1+12*u).toNat,by omega⟩,
   ⟨(p.val.2-(v.origin u).2+20*u).toNat,by omega⟩)

theorem indexed (v : Node) : Function.Injective (index (u := u) v) := by
  intro p q h
  have a := v.box p.property
  have b := v.box q.property
  have x := congrArg (fun z : Size u => z.1.val) h
  have y := congrArg (fun z : Size u => z.2.val) h
  simp only [index] at x y
  exact Subtype.ext (Prod.ext (by omega) (by omega))

noncomputable instance siteFintype (v : Node) : Fintype (Sites u v) :=
  Fintype.ofInjective _ (indexed v)

theorem site_limit (v : Node) : Fintype.card (Sites u v) ≤ (24*u.toNat+1)*(36*u.toNat+1) := by
  simpa [Size] using Fintype.card_le_of_injective _ (indexed (u := u) v)

theorem route_tree (up : 0 < u) (v : Node) :
    ∃ G : Cap.Links (Sites u v) (Cap.Nonroot (⟨v.origin u,(route up v).1⟩ : Sites u v)),
    G.Tree ∧ ∀ e, step (G.left e).val (G.right e).val := by
  apply (route up v).tree
  exact Set.finite_def.mpr ⟨siteFintype v⟩

end VertexDecision.Trace
