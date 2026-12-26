import VertexDecision.RecordWall

namespace VertexDecision.Scan
open Cap Cap.Outline Cap.Patch.Select
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000

variable {V T P B U : Type} {j : T}
    (l : RoofSet T P) (k : InputKey V T P) (sel : Nonroot j → Fin 3)
    (ord : Ordinary P sel → Bool) (nxt : Option P → Option P)
    (floor : Option P → B) (base : U → List B)

abbrev Code (U P : Type) (sel : Nonroot j → Fin 3) := U ⊕ Option P ⊕ Piece P sel

def shellIndex : Code U P sel → SurfaceF U P sel
  | .inl u => .inr (.inl u)
  | .inr (.inl w) => .inr (.inr w)
  | .inr (.inr g) => .inl (.inl g)

variable [DecidableEq P]

def coreCode (p : P) : CoreF U P sel → Code U P sel
  | .inl u => .inl u
  | .inr none => .inr (.inl (some p))
  | .inr (some (.inl (.inl (.inl (.inl i))))) => .inr (.inr (.inl (.inl i)))
  | .inr (some (.inl (.inl (.inl (.inr x))))) => .inr (.inr (.inl (.inr x)))
  | .inr (some (.inl (.inl (.inr x)))) => .inr (.inl (if x = p then none else some x))
  | .inr (some (.inl (.inr (.inl c)))) => .inr (.inr (.inr (0,c)))
  | .inr (some (.inl (.inr (.inr (.inl c))))) => .inr (.inr (.inr (1,c)))
  | .inr (some (.inl (.inr (.inr (.inr c))))) => .inr (.inr (.inr (2,c)))
  | .inr (some (.inr (.inl c))) => .inr (.inr (.inr (3,c)))
  | .inr (some (.inr (.inr c))) => .inr (.inr (.inr (4,c)))

theorem code_eq (p : P) (f : CoreF U P sel) :
    shellIndex sel (coreCode sel p f) = (shellEquiv p sel).symm (.inl f) := by
  rcases f with u|(_|(((i|a)|w)|(i|j|k))|(i|j)) <;> try rfl
  · change Sum.inr (Sum.inr (if w = p then none else some w)) =
      Sum.inr (Sum.inr (exchange p (some w)))
    by_cases e : w = p <;> simp [e,exchange,Equiv.swap_apply_def]

variable [DecidableEq T]

def cornersAt : Code U P sel → List (CoreV V P B sel)
  | .inl u => (base u).map Sum.inr
  | .inr (.inl w) => rimWall l k sel nxt floor w
  | .inr (.inr f) => (patchCorners k sel ord f).map Sum.inl

variable {k} {L : Outline V T P} {p : P} (h : k.Fits L p)
    {nxt} (e : ∀ w, nxt w = L.succ w)
    [Fintype P] [Fintype T] (C : Walls.Base L.perm B U)
    (count : Fintype.card T + 2 = Fintype.card (Option P))
    {base floor} (feet : ∀ w, floor w = C.floor w)
    (low : ∀ u x, x ∈ base u ↔ C.plate u x)

include h e feet low in
theorem record_face (f : CoreF U P sel) (x : CoreV V P B sel) :
    x ∈ cornersAt l k sel ord nxt floor base (coreCode sel k.special f) ↔
      L.coreUses p sel ord C count f x := by
  rw [h.special,coreUses,shellUses,← code_eq]
  generalize coreCode sel p f = g
  rcases g with u|w|a
  · cases x with
    | inl x => simp [cornersAt,shellIndex,original,Walls.uses]
    | inr x =>
      change Sum.inr x ∈ (base u).map Sum.inr ↔ C.plate u x
      simp [low]
  · rw [cornersAt,funext feet]
    cases x with
    | inl x => exact rimWall_top l sel C.floor h e w x
    | inr x => exact rimWall_bottom l sel C.floor e w x
  · cases x with
    | inl x =>
      change Sum.inl x ∈ (patchCorners k sel ord a).map Sum.inl ↔ L.holds p sel ord a x
      simp [patchCorners_ok sel ord h]
    | inr x => simp [cornersAt,shellIndex,original,Walls.uses]

end VertexDecision.Scan
