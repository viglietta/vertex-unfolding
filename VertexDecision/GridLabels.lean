import VertexDecision.BoardLength

namespace VertexDecision.Trace.Build
open VertexDecision.Array Scan Lock.Plate

variable {L n m : ℕ} (Q : Fin m → Equation (Fin n)) (v : Node) (a b : Pt)

def office (x : Node) (L : ℕ) : Listing (Edge L designs x) :=
  (squares L x).filter (· ≠ base _ _ _)

def linked (L : ℕ) (v : Node) (a b : Pt) := (office v L).data.any fun i =>
  let G := joints L designs v
  let x := (G.left i).val
  let y := (G.right i).val
  decide ((x=a ∧ y=b) ∨ (y=a ∧ x=b))

theorem linked_eq (L : ℕ) :
    linked L v a b ↔ (tilesOf L designs v).bond a b := by
  simp only [linked,List.any_eq_true,decide_eq_true_eq,(office v L).all,true_and]
  constructor
  · rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (selected _ _).mpr ((joints _ _ _).edge i)
    · exact (selected _ _).mpr ⟨i,.inr ⟨rfl,rfl⟩⟩
  · rintro ⟨x,y,rfl,rfl,i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨i,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨i,.inr ⟨rfl,rfl⟩⟩

def bonded : Bool :=
  linked (n+3*m) v a b || (taps Q).data.any fun p =>
    decide (v = p.port.owns ∧ a = p.port.point 46 ∧ b = p.port.point 45)

theorem bonded_eq : bonded Q v a b ↔ patch (n+3*m) (active Q) v a b := by
  simp only [bonded,Bool.or_eq_true,linked_eq,List.any_eq_true,(taps Q).all,
    true_and,decide_eq_true_eq,patch]
  apply or_congr Iff.rfl
  constructor
  · exact fun ⟨p,h⟩ => ⟨p.port,p.live,p.use,h⟩
  · rintro ⟨p,act,u,h⟩
    obtain ⟨z,eq⟩ := Option.isSome_iff_exists.mp act
    exact ⟨⟨p,z,u,eq⟩,h⟩

def edgeLabel := Trace.marking (decide ((a.1+a.2)%2 = 0)) (bonded Q v a b)

theorem label_eq : edgeLabel Q v a b = adapt (n+3*m) (active Q) v a b := by
  classical
  unfold edgeLabel adapt
  refine congrArg₂ Trace.marking ?_ ?_
  · exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,even])
  · exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,bonded_eq])

end VertexDecision.Trace.Build
