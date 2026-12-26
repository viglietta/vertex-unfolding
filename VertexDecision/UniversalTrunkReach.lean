import VertexDecision.UniversalTrunk
import VertexDecision.UniversalReach

noncomputable section
namespace VertexDecision.Universal.Trunk
open Trace Trace.Build Relation
open VertexDecision.Array.Spine (Body)
open scoped Classical
set_option maxRecDepth 4096

variable {L : ℕ} {u : ℤ} {feed : Feed L}

theorem first (u : ℤ) (feed : Feed L) (e : LatticeEdges L) :
    (board u L feed).joined (.inl (trunk e)) (.inr e) := by
  have h := seam u feed (e,false)
  simp only [tie] at h
  exact .rel _ _ h

theorem second (u : ℤ) (feed : Feed L) (e : LatticeEdges L) :
    (board u L feed).joined (.inr e) (.inl (crown e)) := by
  have h := seam u feed (e,true)
  simp only [tie] at h
  exact .rel _ _ h

theorem cross_grid (u : ℤ) (feed : Feed L) (e : LatticeEdges L) :
    (board u L feed).joined (.inl (trunk e)) (.inl (crown e)) :=
  .trans _ _ _ (first u feed e) (second u feed e)

theorem grid_walk (u : ℤ) (feed : Feed L) (v : Body L)
    (a b : Pad L designs (node v)) :
    (board u L feed).joined (.inl ⟨v,a⟩) (.inl ⟨v,b⟩) := by
  induction (selected_tree L designs (node v)).1 a b with
  | refl => exact .refl _
  | tail _ h ih =>
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
    · have q := cross_grid u feed ⟨v,e⟩
      simp only [trunk,crown] at q
      exact .trans _ _ _ ih q
    have q := cross_grid u feed ⟨v,e⟩
    simp only [trunk,crown] at q
    exact .trans _ _ _ ih (.symm _ _ q)

theorem joined (u : ℤ) (feed : Feed L) (i : Piece L) :
    (board u L feed).joined i (root (body i)) := by
  rcases i with ⟨v,g⟩|e
  · exact grid_walk u feed v g (base L designs (node v))
  refine .trans _ _ _ (second u feed e) ?_
  exact grid_walk u feed e.1 (crown e).2 (base L designs (node e.1))

theorem owner_step {i j : Piece L} (h : (board u L feed).adj i j) : body i = body j := by
  obtain ⟨p,k,a⟩ := h
  obtain ⟨⟨e,b⟩,_,rfl⟩ := List.mem_map.mp k
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases b <;> rfl

theorem components (u : ℤ) (feed : Feed L) (i j : Piece L) :
    ReflTransGen (board u L feed).adj i j ↔ body i = body j := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (owner_step h)
  intro h
  have k := (joined u feed i).path
  rw [h] at k
  exact k.trans (Board.adj.reverse (joined u feed j).path)

theorem welded (u : ℤ) (feed : Feed L) (i j : Piece L) :
    (board u L feed).joined i j ↔ body i = body j := by
  refine ⟨fun h => (components u feed i j).mp h.path,fun e => ?_⟩
  have k := joined u feed i
  rw [e] at k
  exact .trans _ _ _ k (.symm _ _ (joined u feed j))

def hubAt (L : ℕ) (v : Node) : Piece L :=
  if h : v.used L then root ((node_used v).mp h).choose else root (L:=L) (.inl (0,0))

theorem hub_eq (v : Body L) : hubAt L (node v) = root v := by
  have h := (node_used (node v)).mpr (show ∃ a : Body L, node a = node v from ⟨v,rfl⟩)
  rw [hubAt,dite_eq_left h,node_unique ((node_used _).mp h).choose_spec]

theorem all (u : ℤ) (feed : Feed L) (i : Piece L) :
    ∃ v : Node, v.used L ∧ (board u L feed).joined i (hubAt L v) := by
  refine ⟨node (body i),(node_used _).mpr ⟨_,rfl⟩,?_⟩
  rw [hub_eq]
  exact joined u feed i

variable {n m : ℕ} {Q : Fin m → VertexDecision.Array.Equation (Fin n)}

def mouths (Q : Fin m → VertexDecision.Array.Equation (Fin n)) : Feed (n+3*m) :=
  fun g q => ∃ t : Tap Q, g = t.host ∧ q = t.port.point 45

theorem tap_joined (u : ℤ) (feed : Feed (n+3*m)) (t : Tap Q) :
    (board u (n+3*m) feed).joined (.inl t.host) (hubAt (n+3*m) t.port.owns) := by
  rw [← t.owner_eq,hub_eq]
  exact joined u feed (.inl t.host)

theorem tap_mark (u : ℤ) (t : Tap Q) :
    post u (t.port.point 46) (t.port.point 45) ∈
      (board u (n+3*m) (mouths Q)).corners (.inl t.host) := by
  apply retained u (back (t.port.next 45))
  exact .inr ⟨t,rfl,rfl⟩

end VertexDecision.Universal.Trunk
