import VertexDecision.UniversalAwningSpan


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

def part (sense : Sheet u h Q → Bool) (L : ℚ) (e : Rail u h Q) (d : ℕ)
    (a : ℕ → Turn) (b j : Bool) (l : ℕ) :=
  view sense L e false '' copy d L a b j l

theorem spine (big : 40000 ≤ L) :
    part sense L e d a b j (d+3) = main sense L e := by
  rw [part,copy,center_eq,side_center,end_eq _ big _ false]

theorem retarget (big : 40000 ≤ L) (far : Bool) :
    part sense L e d a b j l = view sense L e far '' copy d L a (far ^^ b) j l := by
  have g : ∀ z, view sense L e far z =
      view sense L e false (Ten.Opening.side L far z) := by
    intro z
    rw [sides,sides]
    cases far
    · rfl
    exact Fabric.mirror _ _ _ (by exact_mod_cast big) z
  have y (z : V2) : view sense L e far (Ten.Opening.side L (far ^^ b) z) =
      view sense L e false (Ten.Opening.side L b z) := by
    rw [g]
    cases far <;> cases b
    · rfl
    · rfl
    · exact congrArg _ (side_square L true z)
    rfl
  simp only [part,copy,Set.image_image,y]

theorem narrow (ok : Decorated d L a) (len : Short d L) (m : l ≤ d+3) :
    Box (mid e) (9/40) (part sense L e d a b j l) := by
  have big : 40000 ≤ L := by exact_mod_cast ok.big
  by_cases g : l = d+3
  · rw [g,spine big]
    exact link_box big
  rintro _ ⟨z,k,rfl⟩
  exact view_bound big (row_rect ok len (by omega : l ≤ d+2) z k)

theorem frame_pin {far : Bool} (g : Block.cell v = Regular.socket e far) :
    Distance.FramePin (Block.face u h v) (Rail.face e) (Rail.tip e far) := by
  cases far
  · exact .inl (Rail.from_pin e g)
  exact .inr (Rail.to_pin e g)

theorem paired {far : Bool} (g : Block.cell v = Regular.socket e far) :
    Regular.paired (Regular.cell h v) (Regular.edge e) (Rail.tip e far) := by
  rcases frame_pin g with k|k
  · exact .inl ((route u h Q).old.pins _ k)
  exact .inr ((route u h Q).old.pins _ k)

variable {S : Tile (Regular.cell h v)} {far : Bool} {l' : ℕ} {b' j' : Bool}

theorem Ready.touch (p : Ready sense L v S) (big : 40000 ≤ L)
    (g : Block.cell v = Regular.socket e far) :
    convexHull ℝ (main sense L e) ∩ convexHull ℝ (corners S) = {read u (Rail.tip e far)} :=
  p.roof.contact big (paired g) (Regular.active e)

theorem Ready.separate (p : Ready sense L v S) (ok : Allowed d L a δ)
    (g : Block.cell v = Regular.socket e far) (m : l ≤ d+2) :
    Disjoint (convexHull ℝ (part sense L e d a b j l)) (convexHull ℝ (corners S)) := by
  rw [retarget (by exact_mod_cast ok.big) far]
  exact p.roof.avoids (paired g) (Regular.active e) ok _ _ _ m

theorem adjacent (ok : Decorated d L a) (m : l ≤ d+2) :
    convexHull ℝ (part sense L e d a b j l) ∩ convexHull ℝ (part sense L e d a b j (l+1)) =
      {view sense L e false (layout d L a b j (l+1) 0)} :=
  pins (Fabric.factor_pos ok.big) _ _ (ok.local_pin b j m)

theorem nonadjacent (ok : Decorated d L a) (g : l+2 ≤ l') (m : l' ≤ d+3) :
    Disjoint (convexHull ℝ (part sense L e d a b j l))
      (convexHull ℝ (part sense L e d a b j l')) :=
  clear (Fabric.factor_pos ok.big) _ _ (ok.local_gap b j g m)

theorem distinct (ok : Decorated d L a) (g : l ≤ d+2) (m : l' ≤ d+2)
    (w : b ≠ b' ∨ j ≠ j') :
    Disjoint (convexHull ℝ (part sense L e d a b j l))
      (convexHull ℝ (part sense L e d a b' j' l')) :=
  clear (Fabric.factor_pos ok.big) _ _ (ok.other_row g m w)

end VertexDecision.Universal.Awning

