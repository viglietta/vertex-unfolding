import VertexDecision.UniversalProngFlexible

noncomputable section
namespace VertexDecision.Universal.Compact
open Flare Regular
open scoped Classical

def Good (M : Mask) (i : Fin 4) :=
  M i = some false ∧ M (i+1) = some false ∧ M (i+2) = none ∧ M (i+3) = some true

def choice (M : Mask) : Option (Fin 4) :=
  if h : ∃ i, Good M i then some h.choose else none

def rise (d : ℝ) := 559*d/(80+680*d)

def apex (d : ℝ) : V2 := (-7/8+rise d,-7/8+rise d)

def shape (d : ℝ) : List V2 :=
  [apex d,Narrow.side d false 1,pin,Narrow.side d false 3,
   turn (Narrow.side d false 0),turn (Narrow.side d false 1),turn pin,
   turn (Narrow.side d false 3),spin 2 pin,
   spin 3 (Narrow.side d true 0),spin 3 pin,spin 3 (Narrow.side d true 2)]

def cut (d : ℝ) (i : Fin 4) := ((shape d).map (spin i)).map move

def rim (d : ℝ) (M : Mask) :=
  (choice M).elim (Regular.rim d M) (cut d)

theorem chosen {M : Mask} {i : Fin 4} (h : choice M = some i) : Good M i := by
  unfold choice at h
  split at h
  · rename_i u
    exact Option.some.inj h ▸ u.choose_spec
  contradiction

theorem length {M : Mask} (d : ℝ) (i : Fin 4) (h : Good M i) :
    (rim d M).length = 12 := by
  have k : ∃ j, Good M j := ⟨i,h⟩
  rw [rim,choice,dite_eq_left k]
  rfl

end VertexDecision.Universal.Compact
