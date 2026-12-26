import VertexDecision.TwinRoof

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare

variable {s : Seeds} {n : ℕ} {η η' : ℝ} {a b a' b' : V3}

theorem test_twin (e : Twin s n η η') (p : Twin3 s n a a') (q : Twin3 s n b b') (k : Bool) :
    Twin s (26*n+10) (testValue a b η k) (testValue a' b' η' k) := by
  cases k
  · exact (p.dot q).neg.mono (by omega)
  exact ((((Twin.one 0).add (e.pow 2)).mul ((p.dot q).pow 2)).sub
    (p.sq.mul q.sq)).mono (by omega)

theorem arrow_twin {v v' : Socket → V3} (e : Twin s n η η')
    (p : ∀ i, Twin3 s n (v i) (v' i)) (j : Fin 4) (b k : Bool) :
    Twin s (52*n+36) (arrowTest v η j b k) (arrowTest v' η' j b k) := by
  have l (a : Arrow) : Twin3 s (n+n+1) (vector v a) (vector v' a) :=
    (p a.2).sub (p a.1)
  exact (test_twin (e.mono (by omega : n ≤ n+n+1)) (l _) (l _) k).mono (by omega)

end VertexDecision.Cap.Patch
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology

open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

variable {x : A.Tile → V2} {η : ℝ}

variable {n m : ℕ} {τ : A.Lift sel}

variable {s : Seeds} {h' ν' depth' d' r' : ℝ}

variable (a : D.TwinRoof X pos δ S s h ν depth d r h' ν' depth' d' r' n)
include a

theorem TwinRoof.sign (e : SmallRat n η) (c) (i : Fin (A.sizeGrid sel)) (j : Fin 4) (b k : Bool) :
    Twin s (3000000*(n+1)) (D.signAt X pos δ S h ν depth d r η c i j b k)
      (D.signAt X pos δ S h' ν' depth' d' r' η c i j b k) := by
  exact (arrow_twin (.fixed (e.mono (by omega))) (a.shape (fun _ => i) c) j b k).mono (by omega)

theorem TwinRoof.angles (e : SmallRat n η) (agree : Agrees s (3000000*(n+1)))
    (u : D.AngleSigns X pos δ S h ν depth d r η) :
    D.AngleSigns X pos δ S h' ν' depth' d' r' η :=
  u.keep fun c i j b k => (agree (a.sign e c i j b k) le_rfl).mp

theorem TwinRoof.edges (e : SmallRat n η) (agree : Agrees s (3000000*(n+1)))
    (u : D.AllEdges X pos δ S h ν depth d r η) :
    D.AllEdges X pos δ S h' ν' depth' d' r' η :=
  angles_iff.mp (a.angles e agree (angles_iff.mpr u))

end VertexDecision.Cap.Pins.Parameters
