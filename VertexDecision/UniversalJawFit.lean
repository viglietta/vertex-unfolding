import VertexDecision.UniversalJawControl
import VertexDecision.UniversalMount

noncomputable section
namespace VertexDecision.Universal.Jaw
open Flare Bar Bar.Node SocketBlock.Piece

variable {s : ℤ} {k : ℝ}

def offset (s : ℤ) (p : XY) (up : Bool) : V2 :=
  -((units s)⁻¹ • realPt (SocketBlock.center s p up))

theorem location (pos : 0 < s) (p : XY) (up : Bool) (q : XY) :
    atCorner (offset s p up) (units s)⁻¹ (point s (SocketBlock.center s p up) q) =
      localPoint q := by
  have sp : 0 < (s:ℝ) := by exact_mod_cast pos
  apply Prod.ext <;> simp [atCorner,offset,point,realPt,units,localPoint] <;> field_simp <;> ring

theorem core (pos : 0 < s) (r : Mark s k) (p : XY) (d δ : ℝ) (up left : Bool)
    {q : XY} (h : q ∈ (SocketBlock.board r p).corners (rack up (arm left 17))) :
    atCorner (offset s p up) (units s)⁻¹ q ∈ convexHull ℝ (vertices d δ up left) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  rw [location pos]
  exact retained _ _ _ _ hz

private theorem noChild (left : Bool) (i : Node) : parent i ≠ arm left 17 := by
  cases i with
  | arm b j =>
    rw [parent]; split
    · nofun
    intro t
    have a := congrArg Fin.val (arm.inj t).2
    change j.val - 1 = 17 at a
    omega
  | _ => nofun

theorem contact (pos : 0 < s) (r : Mark s k) (p : XY) (d δ : ℝ) (up left : Bool)
    {v : Pin SocketBlock.Piece} (h : v ∈ (SocketBlock.board r p).pins) :
    (v.src = rack up (arm left 17) →
      atCorner (offset s p up) (units s)⁻¹ v.left ∈ vertices d δ up left) ∧
    (v.dst = rack up (arm left 17) →
      atCorner (offset s p up) (units s)⁻¹ v.right ∈ vertices d δ up left) := by
  rcases SocketBlock.classify r p h with rfl|rfl|⟨b,i,_,rfl⟩
  · refine ⟨?_,by nofun⟩
    intro e
    have w := (rack.inj e).1
    change false = up at w
    subst up
    have z : atCorner (offset s p false) (units s)⁻¹ p = 0 := by
      simp [offset,atCorner,SocketBlock.center]
    change atCorner _ _ p ∈ _
    rw [z]
    exact (pins _ _ _ _).2.1
  · exact ⟨by nofun,by nofun⟩
  refine ⟨fun e => (noChild left i (rack.inj e).2).elim,?_⟩
  intro e
  change rack b i = rack up (arm left 17) at e
  obtain ⟨rfl,rfl⟩ := rack.inj e
  rw [SocketBlock.seam,location pos]
  have j : SocketBlock.post b (arm left 17) = joint (arm left 17) := by
    cases b <;> cases left <;> decide
  rw [j]
  exact (pins _ _ _ _).1

end VertexDecision.Universal.Jaw
