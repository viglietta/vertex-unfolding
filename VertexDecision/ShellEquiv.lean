import VertexDecision.FullRoof
import VertexDecision.Shell

noncomputable section
namespace VertexDecision.Cap.Outline
open scoped Classical

variable {T P U : Type} {r : T}
variable (special : P) (sel : Nonroot r → Fin 3)

abbrev SurfaceF (U P : Type) (sel : Nonroot r → Fin 3) := Walls.Face (UpperF P sel) U (Option P)
abbrev SurfaceE (P : Type) (sel : Nonroot r → Fin 3) := Edge r P (Ordinary P sel)
abbrev IndexF (U P : Type) (sel : Nonroot r → Fin 3) :=
  Shell.All U (SurfaceE P sel) (UnitDisk P sel) DiskMap.Panel

def exchange (w : Option P) := Equiv.swap none (some special) w

theorem exchange_twice (w : Option P) : exchange special (exchange special w) = w := by
  simp [exchange]

def wallIndex (w : Option P) : Option (SurfaceE P sel) :=
  (exchange special w).map (fun p => along (second p))

def number : SurfaceF U P sel → IndexF U P sel
  | .inl (.inl (.inl (.inl e))) => .inl (.inr (some (along (interior e))))
  | .inl (.inl (.inl (.inr p))) => .inl (.inr (some (along (first p))))
  | .inl (.inl (.inr (k,c))) => .inl (.inr (some (Patch.tag k c)))
  | .inl (.inr f) => .inr f
  | .inr (.inl u) => .inl (.inl u)
  | .inr (.inr w) => .inl (.inr (wallIndex special sel w))

def corePiece : Option (SurfaceE P sel) → SurfaceF U P sel
  | none => .inr (.inr (exchange special none))
  | some (.inl (.inl (.inl (.inl e)))) => .inl (.inl (.inl (.inl e)))
  | some (.inl (.inl (.inl (.inr p)))) => .inl (.inl (.inl (.inr p)))
  | some (.inl (.inl (.inr p))) => .inr (.inr (exchange special (some p)))
  | some (.inl (.inr (.inl i))) => .inl (.inl (.inr (0,i)))
  | some (.inl (.inr (.inr (.inl i)))) => .inl (.inl (.inr (1,i)))
  | some (.inl (.inr (.inr (.inr i)))) => .inl (.inl (.inr (2,i)))
  | some (.inr (.inl i)) => .inl (.inl (.inr (3,i)))
  | some (.inr (.inr i)) => .inl (.inl (.inr (4,i)))

def decode : IndexF U P sel → SurfaceF U P sel
  | .inl (.inl u) => .inr (.inl u)
  | .inl (.inr p) => corePiece special sel p
  | .inr f => .inl (.inr f)

theorem wallIndex_inv (w : Option P) :
    corePiece (U := U) special sel (wallIndex special sel w) = .inr (.inr w) := by
  have e := exchange_twice special w
  unfold wallIndex
  generalize exchange special w = x at e ⊢
  cases x <;> simp [corePiece,along,second,e]

def shellEquiv : SurfaceF U P sel ≃ IndexF U P sel where
  toFun := number special sel
  invFun := decode special sel
  left_inv := by
    rintro ((((i|p)|⟨k,c⟩)|f)|u|w)
    · rfl
    · rfl
    · rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) k
        with rfl|rfl|rfl|rfl|rfl <;> rfl
    · rfl
    · rfl
    · exact wallIndex_inv special sel w
  right_inv := by
    rintro ((u|(_|(((i|p)|p)|(i|j|k))|(i|j)))|f) <;> try rfl
    all_goals simp [decode,corePiece,number,wallIndex,exchange_twice,along,second]

@[simp] theorem left_wall :
    (shellEquiv special sel).symm (Sum.inl (Shell.firstWall (U := U))) =
      .inr (.inr (some special)) := by
  change Sum.inr (Sum.inr (exchange special none)) = _
  simp [exchange]

@[simp] theorem right_wall :
    (shellEquiv special sel).symm (Sum.inl (Shell.filler (U := U) (along (second special)))) =
      .inr (.inr none) := by
  change Sum.inr (Sum.inr (exchange special (some special))) = _
  simp [exchange]

end VertexDecision.Cap.Outline
