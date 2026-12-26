import VertexDecision.UniversalRunFit
import VertexDecision.Kit

noncomputable section
namespace VertexDecision.Universal.Stock
open Flare Tilt Ten Cap Relation
open VertexMachine.UniversalRun (receiver)

abbrev Arm (m : ℕ) := Bool × Fin (m+3)
abbrev Piece (m : ℕ) := Bool ⊕ Arm m
abbrev Tie (m : ℕ) := Option (Arm m)

variable {m : ℕ}

def node (m : ℕ) (j : Bool) (i : ℕ) : Piece m :=
  if h : i < m+3 then .inr (j,⟨i,h⟩) else .inl false

def graph (m : ℕ) : Links (Piece m) (Tie m) where
  left := fun a => a.elim (.inl false) (.inr ·)
  right := fun a => a.elim (.inl true) fun p => node m p.1 (p.2.val+1)

theorem tree (m : ℕ) : (graph m).Tree := by
  have reach (p : Piece m) : ReflTransGen (graph m).Adj p (.inl false) := by
    rcases p with (_|_)|⟨j,i⟩
    · exact .refl
    · exact (graph m).reverse (.single ((graph m).edge none))
    have path (k : ℕ) (le : k ≤ m+3) :
        ReflTransGen (graph m).Adj (node m j k) (.inl false) := by
      induction le using Nat.decreasingInduction with
      | self => simp [node]; exact .refl
      | of_succ k le ih =>
        apply ReflTransGen.head _ ih
        rw [node,dite_eq_left (show k < m+3 from le)]
        exact (graph m).edge (some (j,⟨k,le⟩))
    simpa only [node,dite_eq_left i.isLt] using path i.val i.isLt.le
  apply Links.tree
  · exact fun a b => (reach a).trans ((graph m).reverse (reach b))
  simp [Tie,Piece,Arm,Fintype.card_sum,Fintype.card_option,Fintype.card_prod]
  omega

def sidePin (L : ℚ) (j : Bool) : P2 := base L (if j then 3 else 1)

def vertices (L : ℚ) (m : ℕ) : Piece m → List P2
  | .inl false => (List.finRange 10).map (base L)
  | .inl true => receiver L
  | .inr (j,i) => polygon L j m i.val

def outgoing (L : ℚ) (m : ℕ) : Tie m → P2
  | none => (0,0)
  | some (j,i) => attachment L j m i.val

def incoming (L : ℚ) (m : ℕ) : Tie m → P2
  | none => (0,0)
  | some (j,i) => if i.val + 1 = m+3 then sidePin L j else (0,0)

theorem vertex_bound (L : ℚ) (p : Piece m) :
    5 ≤ (vertices L m p).length ∧ (vertices L m p).length ≤ 10 := by
  rcases p with (_|_)|⟨j,i⟩
  · simp [vertices]
  · simp [vertices,receiver]
  rw [vertices,arities]
  split_ifs <;> omega

theorem outgoing_at (L : ℚ) (e : Tie m) :
    outgoing L m e ∈ vertices L m ((graph m).left e) := by
  rcases e with _|⟨j,i⟩
  · exact List.mem_map.mpr ⟨2,List.mem_finRange _,rfl⟩
  exact exit_pin (Nat.le_of_lt_succ i.isLt) _ _

theorem incoming_at (L : ℚ) (e : Tie m) :
    incoming L m e ∈ vertices L m ((graph m).right e) := by
  rcases e with _|⟨j,i⟩
  · simp [vertices,receiver,graph,incoming]
  change incoming _ _ (some (j,i)) ∈ vertices _ _ (node m j (i.val+1))
  rw [node,incoming]
  split
  · rw [ite_eq_right (by omega)]
    exact origin _ _ _ _
  rw [ite_eq_left (by omega)]
  exact List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩

variable {L : ℚ}

theorem side_ne (p : 0 < L) (j : Bool) : sidePin L j ≠ (0,0) := by
  cases j <;> simp [sidePin,base,socket,p.ne']

theorem side_inj (p : 0 < L) : Function.Injective (sidePin L) := by
  intro i j h
  have e := congrArg Prod.fst h
  cases i <;> cases j <;> simp [sidePin,base,socket] at e ⊢ <;> linarith

theorem led_ne (L : ℚ) (j : Bool) (m i : ℕ) : attachment L j m i ≠ (0,0) := by
  unfold attachment
  split_ifs <;> norm_num

theorem incoming_unique (p : 0 < L) {a b : Tie m}
    (h : (graph m).right a = (graph m).right b)
    (e : incoming L m a = incoming L m b) : a = b := by
  rcases a with _|⟨j,i⟩ <;> rcases b with _|⟨s,k⟩
  · rfl
  · change Sum.inl true = node m s (k.val+1) at h
    unfold node at h
    split at h <;> simp at h
  · change node m j (i.val+1) = Sum.inl true at h
    unfold node at h
    split at h <;> simp at h
  change node m j (i.val+1) = node m s (k.val+1) at h
  unfold node at h
  split_ifs at h <;> simp at h
  · exact congrArg some (Prod.ext h.1 (Fin.ext h.2))
  rw [incoming,incoming,ite_eq_left (by omega),ite_eq_left (by omega)] at e
  have eq : i = k := Fin.ext (by omega)
  rw [eq,side_inj p e]

theorem across (p : 0 < L) {a b : Tie m}
    (h : (graph m).left a = (graph m).right b) : outgoing L m a ≠ incoming L m b := by
  rcases b with _|⟨s,k⟩
  · cases a <;> simp [graph] at h
  change (graph m).left a = node m s (k.val+1) at h
  rw [incoming]
  rcases a with _|⟨j,i⟩
  · change Sum.inl false = node m s (k.val+1) at h
    unfold node at h
    split at h
    · contradiction
    rw [ite_eq_left (by omega)]
    exact (side_ne p s).symm
  change Sum.inr (j,i) = node m s (k.val+1) at h
  unfold node at h
  split at h
  · rw [ite_eq_right (by omega)]
    exact led_ne _ _ _ _
  contradiction

def endpoint (L : ℚ) (m : ℕ) := Sum.elim (outgoing L m) (incoming L m)

theorem once (p : 0 < L) (a b : Tie m ⊕ Tie m)
    (h : (graph m).endAt a = (graph m).endAt b)
    (e : endpoint L m a = endpoint L m b) : a = b := by
  rcases a with a|a <;> rcases b with b|b
  · cases a <;> cases b <;> simp [Links.endAt,graph] at h ⊢; exact h
  · exact (across p h e).elim
  · exact (across p h.symm e.symm).elim
  exact congrArg Sum.inr (incoming_unique p h e)

end VertexDecision.Universal.Stock
