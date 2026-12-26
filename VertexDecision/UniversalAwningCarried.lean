import VertexDecision.UniversalAwningDeck


noncomputable section
namespace VertexDecision.Universal.Awning
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit read)
open VertexDecision.Universal.Distance (Block Rail Box)
open Ten.World (Pose)
open Ten.Opening (Roof)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q}
    {x : XY} {p q : Pt} {i k : Sheet u h Q}


open Branches Ten.Opening
variable {d l : ℕ} {r δ : ℝ} {a : ℕ → Turn} {b j : Bool}
    {sense : Sheet u h Q → Bool} {z : V2}

open Distance (owner owner_used Bounded)
variable {s : ℝ} {D : Design Q s} {S : Tile (Regular.cell h v)}
    {T : Tile (Regular.cell h w)} {far : Bool} {l' : ℕ} {b' j' : Bool}
    {a' : ℕ → Turn} {δ' : ℝ}

def carry (D : Design Q s) (r : Wire.Frame u h Q) (z : V2) := z + D.pos (owner r)

theorem rigid (D : Design Q s) (r : Wire.Frame u h Q) :
    ∀ x y, sq2 (carry D r x - carry D r y) = sq2 (x-y) := by
  intro x y
  simp only [carry,add_sub_add_right_eq_sub]

theorem carries (D : Design Q s) (r : Wire.Frame u h Q) {A B : Set V2}
    (g : Disjoint (convexHull ℝ A) (convexHull ℝ B)) :
    Disjoint (convexHull ℝ (carry D r '' A)) (convexHull ℝ (carry D r '' B)) := by
  rw [StrictTree.move_hull (rigid D r),StrictTree.move_hull (rigid D r)]
  exact Set.disjoint_image_of_injective (StrictTree.move_injective (rigid D r)) g

theorem shift (r : Wire.Frame u h Q) (small : Bounded D (1/100))
    {A : Set V2} {q : ℝ} {c : V2} (g : Box c q A) :
    Box c (q+1/100) (carry D r '' A) := by
  rintro _ ⟨x,p,rfl⟩
  rw [add_comm q]
  exact (dist_triangle _ x _).trans
    (add_le_add (Distance.drift (small _ (owner_used r))) (g _ p))

def stage (D : Design Q s) {v : Distance.Block Q} (S : Tile (Regular.cell h v)) :=
  carry D (Block.face u h v) '' corners S

def layer (D : Design Q s) (sense : Sheet u h Q → Bool) (L : ℚ)
    (e : Rail u h Q) (d : ℕ) (a : ℕ → Turn) (b j : Bool) (l : ℕ) :=
  carry D (Rail.face e) '' part sense L e d a b j l

theorem Ready.stage_bound (p : Ready sense L v S) (small : Bounded D (1/100)) :
    Box (Trace.center (Block.cell v)) (7/8+1/100) (stage D S) :=
  shift _ small p.size

theorem layer_bound (small : Bounded D (1/100)) (ok : Decorated d L a) (len : Short d L)
    (g : l ≤ d+3) : Box (mid e) (9/40+1/100) (layer D sense L e d a b j l) :=
  shift _ small (narrow ok len g)

theorem carries_same (D : Design Q s) (g : Block.cell v = Regular.socket e far) :
    carry D (Block.face u h v) = carry D (Rail.face e) := by
  funext z
  simp only [carry,(frame_pin g).owners]

theorem Ready.hub (p : Ready sense L v S) (big : 40000 ≤ L)
    (g : Block.cell v = Regular.socket e far) :
    convexHull ℝ (layer D sense L e d a b j (d+3)) ∩ convexHull ℝ (stage D S) =
      {carry D (Rail.face e) (read u (Rail.tip e far))} := by
  rw [stage,layer,spine big,carries_same D g]
  exact StrictTree.move_inter (rigid D _) (p.touch big g)

theorem Ready.remote (p : Ready sense L v S) (ok : Allowed d L a δ)
    (g : Block.cell v = Regular.socket e far) (m : l ≤ d+2) :
    Disjoint (convexHull ℝ (layer D sense L e d a b j l)) (convexHull ℝ (stage D S)) := by
  rw [stage,layer,carries_same D g]
  exact carries _ _ (p.separate ok g m)

theorem successor (ok : Decorated d L a) (m : l ≤ d+2) :
    convexHull ℝ (layer D sense L e d a b j l) ∩ convexHull ℝ (layer D sense L e d a b j (l+1)) =
      {carry D (Rail.face e) (view sense L e false (layout d L a b j (l+1) 0))} :=
  StrictTree.move_inter (rigid D _) (adjacent ok m)

theorem skipped (ok : Decorated d L a) (g : l+2 ≤ l') (m : l' ≤ d+3) :
    Disjoint (convexHull ℝ (layer D sense L e d a b j l))
      (convexHull ℝ (layer D sense L e d a b j l')) :=
  carries D _ (nonadjacent ok g m)

theorem different (ok : Decorated d L a) (g : l ≤ d+2) (m : l' ≤ d+2)
    (w : b ≠ b' ∨ j ≠ j') :
    Disjoint (convexHull ℝ (layer D sense L e d a b j l))
      (convexHull ℝ (layer D sense L e d a b' j' l')) :=
  carries D _ (distinct ok g m w)

end VertexDecision.Universal.Awning

