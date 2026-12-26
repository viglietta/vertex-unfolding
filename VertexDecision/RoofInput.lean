import VertexDecision.RoofEval
import VertexDecision.PinCompute

namespace VertexDecision.Dyadic.Layout
open Flare Cap Plates Pins Outline WallLine Patch.Select

variable {U K R T P : Type} [Fintype R] {J : Type}
variable (g f : Layout R (4*Fintype.card R)) (n : ℕ) (H ε : ℚ)

def shifted (v : Belt R) : Point :=
  let t := g.label n v
  if v.2 = 0 ∨ v.2 = 1 then
    let a := f.xy v.1
    let b := f.xy (f.along v.1)
    let u := f.z v.1
    let w := f.z (f.along v.1)
    let s := (t.1-a.1)/(b.1-a.1)
    (t.1,a.2+s*(b.2-a.2)-tol (Jet.bits n)^3*(b.1-a.1)*(H-(u+s*(w-u))))
  else t

def wall (v : Belt R) :=
  let i := if v.2 = 0 then v.1 else f.along v.1
  wallAt (g.shifted f n H v) (g.shifted f n H (f.advance v)) (f.xy i) H (f.z i)
    (g.speeds n (Fintype.card R) H ε v)

def header (h ν δ r : ℚ) (base : Side T → Belt R)
    (key : Bool → P → Side T) : Header (Belt R) T P :=
  ⟨g.shifted f n H,fun b p => g.wall f n H ε (base (key b p)),key,H,h,ν,δ,r⟩

variable {A : Pins U K R} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {d : ℝ} {f} (hf : f.Valid A (X d) (pos d))

include hf

theorem Valid.shifted (v : Belt R) :
    cast2 (g.shifted f n H v) = (g.program A n H ε).low X pos d v := by
  unfold Layout.shifted Parameters.low Pins.pick
  dsimp only
  split
  · simp [trimPoint,raise,WallLine.blend,WallLine.phase,realPair,program,cast2,hf.next,hf.site,hf.height]
  rfl

theorem Valid.wall (j : Option A.WallIndex) :
    (g.wall f n H ε (A.plates.mark j)).Rel
      ((g.program A n H ε).frame X pos d j) ((g.program A n H ε).rate j) := by
  let v := A.plates.mark j
  let i := if v.2 = 0 then v.1 else f.along v.1
  have x : X d (A.plates.ground v) = cast2 (f.xy i) := by
    unfold i
    rw [hf.next]
    unfold ground
    split <;> exact hf.site _
  have y : (pos d (A.plates.ground v)).2.2 = (f.z i:ℝ) := by
    unfold i
    rw [hf.next]
    unfold ground
    split <;> exact hf.height _
  have b := wallAt_ok (g.shifted f n H v) (g.shifted f n H (f.advance v)) (f.xy i) H (f.z i)
    (g.speeds n (Fintype.card R) H ε v)
  rw [← x,← y,hf.march,hf.shifted g n H ε,hf.shifted g n H ε] at b
  unfold Layout.wall
  rw [hf.march]
  exact b

theorem Valid.configuration {j : A.Tile} {sel : Nonroot j → Fin 3}
    {q : Parameters.RecipeAt A sel} (b : (g.program A n H ε).Matches X pos q)
    {key : Bool → A.WallIndex → Side A.Tile}
    (ok : ∀ b p, key b p = A.plan.wall (host A.plates.special b p))
    (h ν δ r : ℚ) {φ : ℝ → ℝ} (k : (δ:ℝ) = φ d) :
    (g.program A n H ε).Configuration X pos φ h ν d r (g.header f n H ε h ν δ r q.base key) := by
  refine ⟨hf.shifted g n H ε,?_,ok,rfl,rfl,rfl,k,rfl⟩
  intro l p
  simp only [header,b.base,ok,A.plan_start]
  exact hf.wall g n H ε _

end VertexDecision.Dyadic.Layout
