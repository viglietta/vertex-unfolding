import VertexDecision.UniversalDistrictPanel

noncomputable section
namespace VertexDecision.Universal.District
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate Member LeadsOf Address Parts endpiece)
open Distance (Routed Box Bounded near_iff)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End (Range)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (rate u)} {M : Sheet u h Q → Motion} {L : ℚ}
    {z : Slot} {i : Fin 8} {t : Build.Test} {k : Lattice.Parts Q}
    {A B : Set V2} {p x y c l r : V2} {b up key : Bool}
    {s d δ : ℝ} {S : LeadsOf u h Q}

open PhysicalHinge (Installed socket shift_view)
open Ten.Contact (tipPlate)
variable {mbr : Member} {Z : Member → Pose} {f : z.used (n+3*m)} {e : Build.code Q z 3 = some .hinge}
    {large : 10^9 ≤ u} {big : 40000 ≤ L}

def leftX : Member → ℝ
  | .upperKey => 7
  | .lowerKey => -9
  | _ => -1

def rightX : Member → ℝ
  | .upperKey => 9
  | .lowerKey => -7
  | _ => 1

def floorY (l r : V2) : Member → ℝ
  | .low => r.2-23/8
  | .top => -1/10
  | .upperKey => l.2-21/25
  | .lowerKey => r.2-7/8
  | _ => -1/5

def roofY (l r : V2) : Member → ℝ
  | .top => l.2+23/8
  | .low => 1/10
  | .upperKey => l.2+7/8
  | .lowerKey => r.2+21/25
  | _ => 1/5

def strip (c l r : V2) (i : Member) (x : V2) :=
  leftX i ≤ x.1-c.1 ∧ x.1-c.1 ≤ rightX i ∧
  floorY l r i ≤ x.2-c.2 ∧ x.2-c.2 ≤ roofY l r i

theorem convex_strip (g : ∀ x ∈ A, strip c l r mbr x) :
    ∀ x ∈ convexHull ℝ A, strip c l r mbr x := by
  have left (y : V2) (p : y ∈ A) : dot2 (-1,0) y ≤ -(leftX mbr + c.1) := by
    simp [dot2]; linarith only [(g y p).1]
  have right (y : V2) (p : y ∈ A) : dot2 (1,0) y ≤ rightX mbr + c.1 := by
    simp [dot2]; linarith only [(g y p).2.1]
  have low (y : V2) (p : y ∈ A) : floorY l r mbr + c.2 ≤ y.2 := by
    linarith only [(g y p).2.2.1]
  have high (y : V2) (p : y ∈ A) : y.2 ≤ roofY l r mbr + c.2 := by
    linarith only [(g y p).2.2.2]
  intro x p
  have b := UniversalWrite.hull_bound left p
  have t := UniversalWrite.hull_bound right p
  simp [dot2] at b t
  exact ⟨by linarith only [b],by linarith only [t],by linarith only [UniversalWrite.hull_depth low p],
    by linarith only [UniversalWrite.hull_heights high p]⟩

theorem limits (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) r)
    (m : strip c l r mbr x) :
    Mouth.window (c+l) (c+r) mbr x ∧ dist x c ≤ 82 := by
  rw [← near_iff]
  cases mbr <;>
    simp [Mouth.window,strip,floorY,roofY,leftX,rightX,Slide.Near,abs_le] at lo hi m ⊢ <;>
    repeat' first | apply And.intro | linarith only [lo,hi,m]

def seat (c : V2) (up key : Bool) := c +
  (if up then if key then ((8,7/8):V2) else (0,23/8)
   else if key then (-8,-7/8) else (0,-23/8))

theorem remote (m : strip c l r mbr x) (ne : mbr ≠ socket up key) :
    1/2 < dist x (seat c up key) := by
  by_contra! e
  rw [← near_iff] at e
  cases up <;> cases key <;> cases mbr <;> try contradiction
  all_goals simp [seat,strip,floorY,roofY,leftX,rightX,Slide.Near,abs_le] at m e
  all_goals linarith only [m,e]

end VertexDecision.Universal.District
