import VertexDecision.DyadicVaried
import VertexDecision.DyadicTargets

namespace VertexDecision.Dyadic
open Flare Cap Cap.Pins Cap.Plates Cap.WallLine

structure Layout (R : Type) (m : ℕ) where
  xy : R → ℚ × ℚ
  z : R → ℚ
  along : R → R
  back : R → R
  twin : R → R
  advance : Belt R → Belt R
  index : Belt R ≃ Fin m

variable {R : Type} {m : ℕ}
namespace Layout

def label (g : Layout R m) (n : ℕ) :=
  targets (2*n+1) (Jet.bits n) g.along g.back g.twin g.xy g.index

def low (g : Layout R m) (n : ℕ) (H : ℚ) (u : Belt R) : ℚ × ℚ :=
  let t := g.label n u
  if u.2 = 0 ∨ u.2 = 1 then
    let a := g.xy u.1
    let b := g.xy (g.along u.1)
    let v := g.z u.1
    let w := g.z (g.along u.1)
    let s := (t.1 - a.1)/(b.1 - a.1)
    (t.1, a.2 + s*(b.2-a.2) - tol (Jet.bits n)^3 * (b.1-a.1) * (H - (v+s*(w-v))))
  else t

def row (g : Layout R m) (n : ℕ) (H : ℚ) (k : Fin m) : Input :=
  let u := g.index.symm k
  let i := if u.2 = 0 then u.1 else g.along u.1
  let a := g.low n H u
  let b := g.low n H (g.advance u)
  let dx := b.1-a.1
  let dy := b.2-a.2
  let c := g.xy i
  let z := g.z i
  let r := (dx*(c.2-a.2) - dy*(c.1-a.1)) / ((dx*dx+dy*dy)*(H-z))
  ⟨dx,dy,r*(-dy)⟩

variable {U K : Type} (A : Pins U K R) (X : A.Bottom → V2) (pos : A.Bottom → V3)
  (g : Layout R m)

structure Valid : Prop where
  site : ∀ i, A.site X i = realPair (g.xy i)
  height : ∀ i, (pos (A.point i)).2.2 = (g.z i:ℝ)
  next : g.along = A.along
  prev : g.back = A.along.symm
  pair : g.twin = A.plates.twin
  march : g.advance = A.plates.march

variable {A X pos g} (h : g.Valid A X pos) (n : ℕ) (H : ℚ)

include h in
theorem Valid.low (u : Belt R) : realPair (g.low n H u) =
    A.pick X pos H ((2^(Jet.bits n):ℝ)⁻¹ ^ 3) (fun v => realPair (g.label n v)) u := by
  unfold Layout.low pick
  dsimp only
  split
  · simp [trimPoint,raise,blend,WallLine.phase,realPair,h.next,h.site,h.height]
  rfl

include h in
theorem Valid.matches (u : Belt R) :
    Matches (g.row n H (g.index u)) (A.fence X pos (fun v => realPair (g.low n H v)) H u) := by
  have x : X (A.plates.ground u) = realPair (g.xy (if u.2 = 0 then u.1 else g.along u.1)) := by
    rw [h.next]
    unfold ground
    split <;> exact h.site _
  have y : (pos (A.plates.ground u)).2.2 = (g.z (if u.2 = 0 then u.1 else g.along u.1):ℝ) := by
    rw [h.next]
    unfold ground
    split <;> exact h.height _
  constructor <;>
    simp [row,fence,fitted,h.march,x,y,Frame.span,Frame.speed,realPair,Cell.turn,Plane.det,sq2,dot2]

end Layout
end VertexDecision.Dyadic
