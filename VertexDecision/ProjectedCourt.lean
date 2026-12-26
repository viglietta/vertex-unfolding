import VertexDecision.CourtPlan
import VertexDecision.PatchTile

noncomputable section
namespace VertexDecision
open Flare Flare.Plane Separation

namespace Slice

def squeeze (d : ℝ) (x : V2) : V2 := (x.1,d*x.2)
def recover (d : ℝ) (p : V3) : V2 := squeeze d⁻¹ (xy p)

theorem unsqueeze {d : ℝ} (h : 0 < d) (x : V2) :
    squeeze d⁻¹ (squeeze d x) = x := by
  ext <;> simp [squeeze,h.ne']

theorem squeeze_turn (d : ℝ) (p x y : V2) : Cell.turn (squeeze d p) (squeeze d x) (squeeze d y) =
    d * Cell.turn p x y := by
  simp [squeeze,Cell.turn,det]
  ring

theorem squeeze_hull {I : Type} (d : ℝ) {S : Set I} {Y : I → V2} {x : V2}
    (k : x ∈ convexHull ℝ (Y '' S)) :
    squeeze d x ∈ convexHull ℝ ((squeeze d ∘ Y) '' S) := by
  let T := convexHull ℝ ((squeeze d ∘ Y) '' S)
  have h : Convex ℝ (squeeze d ⁻¹' T) := by
    intro a u b v r s p q e
    change squeeze d (r • a + s • b) ∈ T
    have eq : squeeze d (r • a + s • b) = r • squeeze d a + s • squeeze d b := by
      ext <;> simp [squeeze] <;> ring
    rw [eq]
    exact convex_convexHull ℝ _ u v p q e
  refine convexHull_min ?_ h k
  rintro _ ⟨i,a,rfl⟩
  exact subset_convexHull ℝ _ ⟨i,a,rfl⟩

theorem recover_hull {I : Type} {d : ℝ} (h : 0 < d) {S : Set I} {Y : I → V2} {x : V2}
    (k : x ∈ convexHull ℝ ((squeeze d ∘ Y) '' S)) :
    squeeze d⁻¹ x ∈ convexHull ℝ (Y '' S) := by
  have e : squeeze d⁻¹ ∘ (squeeze d ∘ Y) = Y := funext fun i => unsqueeze h _
  simpa only [e] using squeeze_hull d⁻¹ k

theorem Meet.squeeze_map {I : Type} {d : ℝ} (h : 0 < d) {S T : Set I} {Y : I → V2}
    (m : Meet Y S T) : Meet (squeeze d ∘ Y) S T := by
  intro x a b
  have p := squeeze_hull d (m _ (recover_hull h a) (recover_hull h b))
  rwa [show squeeze d (squeeze d⁻¹ x) = x by ext <;> simp [squeeze,h.ne']] at p

end Slice

namespace Cap.Outline
open Slice Patch

variable {V T P : Type} {L : Outline V T P} {special : P}
variable {low : V → V2} {u : Side T → V2} {mouth : Bool → P → Bool → V2} {N : Bool × P → V2}
variable {S R : Set (Corner V T P)} {d : ℝ}

theorem Court.forced (g : L.Court special low u mouth) (v : L.Streets special low u mouth N)
    (p : L.carrier special S) {x : V2} {w : Option P} (a : L.beyondSide special low mouth w x)
    (b : x ∈ convexHull ℝ (placeAt low u mouth N '' S)) : L.onStreet special w S := by
  rcases p with ⟨A,q,_,rfl⟩|⟨j,q⟩
  · rw [Set.image_image] at b
    have e : (fun i => placeAt low u mouth N (embedAtom i)) = lay low u := projectAtom _ _ _ _
    rw [e] at b
    exact (g.avoids q a b).elim
  by_cases e : w = j
  · exact e.symm ▸ q
  rcases Part.cover (v.wall_piece q) b with y|y
  · exact (g.avoids (L.old_replaced j) a y).elim
  exact (g.outside.pairs _ _ _ e a y).elim

structure Overlay (L : Outline V T P) (special : P) (low : V → V2) (u : Side T → V2)
    (mouth : Bool → P → Bool → V2) (N : Bool × P → V2)
    (d : ℝ) (v : Corner V T P → V3) : Prop where
  positive : 0 < d
  court : L.Court special low u mouth
  streets : L.Streets special low u mouth N
  slots : L.Slotted special low u mouth N
  projection : flatPlan v = squeeze d ∘ placeAt low u mouth N

variable {v : Corner V T P → V3}

theorem Overlay.triangles (g : L.Overlay special low u mouth N d v)
    (i j : Raw T P) :
    Meet (flatPlan v) (marks (L.roof special i)) (marks (L.roof special j)) := by
  rw [g.projection]
  exact (g.court.all g.streets (L.roof_carrier special _) (L.roof_carrier special _)).squeeze_map g.positive

theorem Overlay.orient (g : L.Overlay special low u mouth N d v) (i : Raw T P) (b : Bool) :
    signed (flatPlan v) ((L.roof special i).order b) ≠ 0 := by
  rw [g.projection]
  simp only [signed,Function.comp_apply,squeeze_turn]
  exact mul_ne_zero g.positive.ne' (g.slots.order i b)

theorem Overlay.forced (g : L.Overlay special low u mouth N d v)
    (p : L.carrier special S) {f : V3 → Prop} (t : Tile v S f) {x : V3} {w : Option P}
    (a : L.beyondSide special low mouth w (recover d x)) (b : Hull f x) : L.onStreet special w S := by
  have k := t.project b
  rw [g.projection] at k
  exact g.court.forced g.streets p a (recover_hull g.positive k)

end Cap.Outline
end VertexDecision
