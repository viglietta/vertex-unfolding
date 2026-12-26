import VertexDecision.UniversalImprintPins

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

open Cap

variable {g : F → V2 → V2}

def flagAt {U K : Type} (A : Kit U K) (g : U → V2 → V2) (v : A.Flag) := g v.1 v.2.val

theorem orient {U K : Type} [Fintype U] [Fintype K] [Nonempty U] (A : Kit U K)
    (k : U → V2 → V2) (b : U → Bool)
    (pos : ∀ i, 0 < A.scale i)
    (e : ∀ i x y z, Cell.turn (k i x) (k i y) (k i z) =
      A.scale i * sign (b i) * Cell.turn x y z) :
    (A.pins.reorient b).ConvexRows (flagAt A k) := by
  rintro ⟨u,x⟩ ⟨v,y⟩ eq ne next
  change u = v at eq
  subst v
  have d : y.val ≠ x.val := fun t => ne (congrArg (Sigma.mk u) (Subtype.ext t))
  rw [Pins.next_corner] at next ⊢
  change _ ≠ if b u then _ else _ at next
  have fix := pos u
  change 0 < Cell.turn (flagAt A k ⟨u,x⟩)
    (flagAt A k (if b u then _ else _)) (flagAt A k ⟨u,y⟩)
  cases h : b u
  · rw [h,ite_eq_right (by decide)] at next
    let z := (A.ring u).around x
    have c : y.val ≠ z.val := fun g => next (congrArg (Sigma.mk u) (Subtype.ext g))
    have r := ((((A.ring u).goes x).2.2 y y.property).resolve_left d).resolve_left c
    change 0 < Cell.turn (k u x) (k u z) (k u y)
    rw [e,h]
    exact mul_pos (by simpa [sign] using fix) r
  rw [h,ite_eq_left rfl] at next
  let z := (A.ring u).around.symm x
  have c : y.val ≠ z.val := fun g => next (congrArg (Sigma.mk u) (Subtype.ext g))
  have t := ((A.ring u).goes z).2.2 y y.property
  rw [show (A.ring u).next z = x from (A.ring u).around.apply_symm_apply x] at t
  have r := (t.resolve_left c).resolve_left d
  change 0 < Cell.turn (k u x) (k u z) (k u y)
  change 0 < Cell.turn z.val x.val y.val at r
  rw [e,h]
  have rev : Cell.turn x.val z.val y.val = -Cell.turn z.val x.val y.val := by
    simp [Cell.turn,Plane.det]; ring
  rw [rev]
  simpa [sign] using mul_pos fix r

theorem faces [Fintype F] [Nonempty F] (s : Seating r a L) (d : ℕ) (α : ℕ → Turn)
    (h : Direct g) (root : F) (t : D.graph.Tree) (c : Exclusive.Clear D.pins) (big : 40000 ≤ L) :
    let A := s.full root t c big d
    (A.pins.reorient (bit s d)).ConvexRows (flagAt A (layout s d α g)) := by
  apply orient _ _ _ _ (direct s d α h)
  rintro (i|⟨w,j⟩)
  · exact one_pos
  exact sq_pos_of_pos (s.good w)

end VertexDecision.Universal.Imprint
