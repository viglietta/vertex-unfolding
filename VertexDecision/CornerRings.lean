import VertexDecision.LowRays
import VertexDecision.ArcFlags

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Cell Plates

variable {U K R : Type} (A : Pins U K R)

def ray (X : A.Bottom → V2) : Belt R → V2
  | (x,0) => outputRay (A := A) X (A.along.symm x)
  | (x,1) => inputRay (A := A) X x
  | (x,2) => Compass.one (inputRay (A := A) X x) (exitRay (A := A) X x)
  | (x,3) => Compass.two (inputRay (A := A) X x) (exitRay (A := A) X x)

def ringKey (x : R) : Fin 4 → Token R
  | 0 => (x,1)
  | 1 => (x,2)
  | 2 => (x,3)
  | 3 => (A.plates.twin x,5)

def part (X : A.Bottom → V2) (x : R) :=
  Compass.point (inputRay (A := A) X x) (exitRay (A := A) X x)

theorem onRing (x : R) (i : Fin 4) :
    A.plates.loc (A.ringKey x i) = .inr (A.point (A.along x)) ∧
    A.plates.ground (A.plates.low (A.ringKey x i)) = A.point (A.along x) := by
  rcases phases i with rfl|rfl|rfl|rfl
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨congrArg Sum.inr (pin_at x),pin_at x⟩

theorem readRay (X : A.Bottom → V2) (x : R) (i : Fin 4) :
    A.ray X (A.plates.low (A.ringKey x i)) = A.part X x i := by
  rcases phases i with rfl|rfl|rfl|rfl <;> try rfl
  change outputRay (A := A) X (A.along.symm (A.along (A.plates.twin x))) =
    outputRay (A := A) X (A.plates.twin x)
  rw [Equiv.symm_apply_apply]

theorem readRing (z : Token R) (b : A.Bottom) (h : A.plates.loc z = .inr b) :
    ∃ x i, z = A.ringKey x i ∧ A.point (A.along x) = b := by
  rcases z with ⟨x,i⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl
  · cases h
  · exact ⟨x,0,rfl,Sum.inr.inj h⟩
  · exact ⟨x,1,rfl,Sum.inr.inj h⟩
  · exact ⟨x,2,rfl,Sum.inr.inj h⟩
  · cases h
  · exact ⟨A.plates.twin x,3,Prod.ext (A.plates.twin_twin x).symm rfl,
       (pin_at x).trans (Sum.inr.inj h)⟩

theorem nextRing (x : R) (i : Fin 4) (h : i ≠ 3) :
    A.plates.proceed (A.ringKey x i) = A.ringKey x (i+1) := by
  rcases phases i with rfl|rfl|rfl|rfl <;> first | rfl | contradiction

theorem lastRing (x : R) :
    A.plates.proceed (A.ringKey x 3) = A.ringKey (A.plates.twin x) 0 := rfl

variable {A} {X : A.Bottom → V2} (G : A.Drawing X)

namespace Drawing
include G

theorem principal (x : R) (h : x ≠ A.plates.twin x) :
    Compass.Sector (inputRay (A := A) X x) (exitRay (A := A) X x)
      (inputRay (A := A) X (A.plates.twin x)) (exitRay (A := A) X (A.plates.twin x)) := by
  unfold exitRay
  rw [A.plates.twin_twin]
  exact G.junction x _ h (pin_at x).symm

theorem on_circle (w : Belt R) : sq2 (A.ray X w) = 1 := by
  rcases w with ⟨x,i⟩
  rcases phases i with rfl|rfl|rfl|rfl
  · exact (G.ray_data (A.along.symm x)).2.1
  · exact (G.ray_data x).1
  · exact (G.arc x).first.1
  · exact (G.arc x).second.1

theorem radial (z : Token R) (b : A.Bottom) (h : A.plates.loc z = .inr b) :
    0 < det (A.ray X (A.plates.low z)) (A.ray X (A.plates.low (A.plates.proceed z))) := by
  obtain ⟨x,i,rfl,_⟩ := A.readRing z b h
  by_cases e : i = 3
  · subst i
    rw [A.lastRing,A.readRay,A.readRay]
    exact (G.ray_data (A.plates.twin x)).2.2
  · rw [A.nextRing x i e,A.readRay,A.readRay]
    exact (G.arc x).forward i e

theorem ring_support (z w : Token R) (b : A.Bottom) (h : A.plates.loc z = .inr b)
    (k : A.plates.loc w = .inr b) (l : w ≠ z) (r : w ≠ A.plates.proceed z) :
    0 < Cell.turn (A.ray X (A.plates.low z)) (A.ray X (A.plates.low (A.plates.proceed z)))
      (A.ray X (A.plates.low w)) := by
  obtain ⟨x,i,rfl,rfl⟩ := A.readRing z b h
  obtain ⟨y,j,rfl,e⟩ := A.readRing w _ k
  have cases' := same_corner e.symm
  rw [A.readRay,A.readRay]
  by_cases t : i = 3
  · subst i
    rw [A.lastRing] at r ⊢
    rw [A.readRay]
    by_cases q : x = A.plates.twin x
    · rw [← q] at r ⊢
      have u : x = y := cases'.elim id (fun e => q.trans e)
      subst y
      exact (G.arc x).support 3 j (fun e => l (congrArg _ e)) (fun e => r (congrArg _ e))
    · rcases cases' with eq|eq
      · subst y
        exact (G.principal x q).before j (fun e => l (congrArg _ e))
      · subst y
        exact (G.principal x q).after j (fun e => r (congrArg _ e))
  · rw [A.nextRing x i t] at r ⊢
    rw [A.readRay]
    by_cases eq : x = y
    · subst y
      exact (G.arc x).support i j (fun e => l (congrArg _ e)) (fun e => r (congrArg _ e))
    · have v := cases'.resolve_left eq
      subst y
      exact (G.principal x eq).external i j t

end Drawing
end VertexDecision.Cap.Pins
