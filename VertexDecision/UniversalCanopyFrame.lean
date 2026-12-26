import VertexDecision.UniversalCanopyKeys

noncomputable section
namespace VertexDecision.Universal.Canopy
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet Frame route)
open VertexDecision.Universal.Lattice (unit read rate)
open Distance (Block Rail Box FramePin Bounded Routed)
open Ten.World (Pose)
open Branches Ten.Opening
open Awning (carry layer Short Far chart)
open scoped Classical
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q} {x y : XY}
    {i k : Sheet u h Q} {sense : Sheet u h Q → Bool} {S : TileTime.Stations L sense}
    {big : 40000 ≤ L} {large : 10^9 ≤ u} {s δ ε : ℝ} {D : Design Q s}
    {p q : Frame u h Q} {M : Sheet u h Q → Motion} {A B : Set V2}
    {b j b' j' : Bool} {d l l' : ℕ} {a : ℕ → Turn}


open VertexDecision.Universal.Lattice (endpiece Address LeadsOf StationPart)
open TileTime (stations preset)
variable {E : Design Q (rate u)} {z : Lattice.Parts Q} {t : LeadsOf u h Q}

open UniversalWrite (Stage)

theorem rigid (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense) (p : Frame u h Q)
    (x y : V2) : sq2 ((position D big S p).view x - (position D big S p).view y) = sq2 (x-y) := by
  simp only [position,PhysicalHinge.shift_view,add_sub_add_left_eq_sub]

theorem orientation (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (p : Frame u h Q) (x y z : V2) :
    let g := (position D big S p).view
    Cell.turn (g x) (g y) (g z) = Cell.turn x y z :=
  direct D big S p x y z

theorem frame_joint (small : Bounded D (1/100)) (q : Pin (Frame u h Q)) (k : q ∈ (Wire.frame u h Q).pins) :
    hit D big S q.src q.left = hit D big S q.dst q.right ∧
    convexHull ℝ (core D big S q.src) ∩ convexHull ℝ (core D big S q.dst) =
      {hit D big S q.src q.left} := by
  have t : FramePin q.src q.dst q.left := by
    left
    have eq : Wire.contact q.src q.dst q.left = q := by
      have e := Outlet.same q k
      cases q
      simp only at e
      rw [e]
      rfl
    rw [eq]
    exact k
  rw [hit_eq,hit_eq,core_eq,core_eq]
  exact ⟨by rw [t.owners,Outlet.same q k],(pinned small t).2⟩

theorem frame_clear (small : Bounded D (1/100)) (ne : p ≠ q)
    (g : ¬ (route u h Q).board.adj (.inl p) (.inl q)) :
    Disjoint (convexHull ℝ (core D big S p)) (convexHull ℝ (core D big S q)) := by
  rw [core_eq,core_eq]
  exact (unpinned small ne g).disjoint

theorem local_clear (small : Bounded D (1/100)) (ne : p ≠ q)
    (g : ¬ (Wire.frame u h Q).adj p q) :
    Disjoint (convexHull ℝ (core D big S p)) (convexHull ℝ (core D big S q)) := by
  refine frame_clear small ne ?_
  intro v
  obtain ⟨x,a|a⟩ := Distance.frame_adj.mp v
  · exact g ⟨_,a,.inl ⟨rfl,rfl⟩⟩
  exact g ⟨_,a,.inr ⟨rfl,rfl⟩⟩

theorem stable (small : Bounded D (1/100)) (ne : p ≠ q)
    (g : ¬ (route u h Q).board.adj (.inl p) (.inl q)) (σ τ : Stage) :
    Imprint.clears (core D big S p) (core D big S q) σ τ :=
  Imprint.unchanged ((List.finite_toSet _).image _) ((List.finite_toSet _).image _)
    (frame_clear small ne g)

theorem lead (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (t : LeadsOf u h Q) :
    hit D big S (Wire.tail t) ((route u h Q).site t) =
      D.pos (Lattice.owner t) + read u ((route u h Q).site t) := by
  rw [hit_eq,show Distance.owner (Wire.tail t) = Lattice.owner t from Wire.owns t]

theorem lead_joint (g : District.Window E h large big (endpiece t) A) :
    convexHull ℝ (core E big (stations h Q large big) (Wire.tail t)) ∩ convexHull ℝ A =
      {hit E big (stations h Q large big) (Wire.tail t) ((route u h Q).site t)} := by
  rw [core_eq]
  exact connected g

theorem lead_clear (g : District.Window E h large big z A) (tr : Routed E M)
    (ok : Allowed d L a δ) (len : Awning.Short d L)
    (diff : ¬(route u h Q).board.adj (.inl p) (.inr z)) :
    Disjoint (convexHull ℝ (core E big (stations h Q large big) p)) (convexHull ℝ A) := by
  rw [core_eq]
  exact no_device g tr ok len diff

theorem lead_side (g : District.Window E h large big z A) (tr : Routed E M)
    (ok : Allowed d L a δ) (len : Awning.Short d L) (e : Decor.active (.inr z : Sheet u h Q) = true) :
    Disjoint (convexHull ℝ (core E big (stations h Q large big) p)) (convexHull ℝ A) := by
  refine lead_clear g tr ok len ?_
  intro w
  obtain ⟨t,rfl,rfl⟩ := cross_edge.mp w
  exact Bool.false_ne_true ((Decor.end_off t).symm.trans e)

theorem lead_stable (g : District.Window E h large big z A) (tr : Routed E M)
    (ok : Allowed d L a δ) (len : Awning.Short d L)
    (diff : ¬(route u h Q).board.adj (.inl p) (.inr z)) (fin : A.Finite) (σ τ : Stage) :
    Imprint.clears (core E big (stations h Q large big) p) A σ τ :=
  Imprint.unchanged ((List.finite_toSet _).image _) fin (lead_clear g tr ok len diff)

end VertexDecision.Universal.Canopy
