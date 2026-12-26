import VertexDecision.UniversalImprintMarks

noncomputable section
namespace VertexDecision.Universal.Imprint
open Flare Tilt Branches Ten Ten.World UniversalWrite
open Decor (Seating Rims Weld Sound main)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {d : ℕ}
    {r : Rims flip} {a : Sound D} {L : ℚ} {α : ℕ → Turn}

open Cap Filter _root_.Topology
variable {g : F → V2 → V2} {s : Seating r a L} {σ : F → Stage}

variable [Fintype F] [Nonempty F] {root : F} {t : D.graph.Tree}
    {c : Exclusive.Clear D.pins} {big : 40000 ≤ L}

theorem setup (m : Base r g σ) (h : Opening.Decorated d L α) (v : Fringe s d α g)
    {C : (s.full root t c big d).Flag → P2} (fit : (s.full root t c big d).Scaled (real2 ∘ C)) :
    let A := s.full root t c big d
    let H := printed s root t c big d
    H.SetUp (real2 ∘ A.pins.reprint (bit s d) C) (carry flip σ d)
      (flagAt A (layout s d α g)) := by
  intro A H
  refine ⟨?_,faces s d α m.direct root t c big,pinned s α m.pin root t c big,?_,
    staged m s d α c,?_⟩
  · intro x y e
    refine Eq.trans ?_ (A.pins.reprint_sq (bit s d) C e).symm
    rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    change i = j at e
    subst j
    exact (length s d α m.rigid i x y).trans (fit i x y).symm
  · intro k
    rw [Pins.print_marks,Pins.print_marks]
    unfold H A
    rw [marked,marked]
    exact connected m h v c k
  intro i k ne e
  have q := frees m h v i k ne e
  filter_upwards [q] with z f
  rw [Pins.print_marks,Pins.print_marks,Pins.motion_marks,Pins.motion_marks]
  unfold H A
  rw [marked,marked]
  exact f

theorem open_all (m : Base r g σ) (h : Opening.Decorated d L α) (v : Fringe s d α g)
    {C : (s.full root t c big d).Flag → P2} (fit : (s.full root t c big d).Scaled (real2 ∘ C)) :
    let A := s.full root t c big d
    ∃ z, (printed s root t c big d).Clean (real2 ∘ A.pins.reprint (bit s d) C) z :=
  (setup m h v fit).realize

end VertexDecision.Universal.Imprint
