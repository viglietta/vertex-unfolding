import VertexDecision.Staged

noncomputable section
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
variable (agree : Agrees s (3000000*(n+1)))
include a

namespace TwinRoof

theorem low (v : Belt R) :
    Twin2 s (20*(n+1)) (D.low X pos d v) (D.low X pos d' v) :=
  a.data.twinLow a.view a.base v

theorem centers (i : Side A.Tile) :
    Twin2 s (23*(n+1)) (D.centers X pos S ν d i) (D.centers X pos S ν' d' i) :=
  let u := Twin2.fixed (s := s) (a.center i.2)
  (u.add ((u.sub (a.low _)).smul a.opening)).mono (by omega)

theorem lifted (b p i) :
    Twin2 s (512*(n+1)) (D.lifted X pos h r d b p i) (D.lifted X pos h' r' d' b p i) :=
  a.data.twinLifted a.view a.base a.high a.curve b p i

theorem yard (y : A.Yard) :
    Twin2 s (512*(n+1)) (D.yard X pos h r d y) (D.yard X pos h' r' d' y) := by
  rcases y with i|v|⟨v,b,i⟩
  · exact (a.view i).mono (by omega)
  · exact (a.low v).mono (by omega)
  exact twinFitted (a.low v) (a.low (A.plates.march v)) (a.view _) (.fixed a.data.height)
    (a.base _).2.2 (twinSlot (.fixed (a.data.rate _)) a.high a.curve b i)

include agree

theorem safe (k : A.Safe (D.yard X pos h r d)) : A.Safe (D.yard X pos h' r' d') := by
  let _ := Fintype.ofSurjective _ A.point_onto
  have ok (x y z) := ((a.yard x).turn (a.yard y) (a.yard z)).pos agree (by omega)
  constructor
  · exact ⟨fun u v m g => (k.1.distant u v m g).twin a.yard agree (by omega),
      fun u v m g => (k.1.absent u v m g).twin a.yard agree (by omega),
      fun v w m g z => (k.1.far v w m g z).twin a.yard agree (by omega)⟩
  intro x
  exact ⟨fun z h => (ok _ _ _).mp ((k.2 x).base z h),
    fun z h => (ok _ _ _).mp ((k.2 x).head z h),fun z h => (ok _ _ _).mp ((k.2 x).tail z h)⟩

theorem ring (k : A.plan.RingPlan (D.low X pos d) (D.centers X pos S ν d)) :
    A.plan.RingPlan (D.low X pos d') (D.centers X pos S ν' d') := by
  have u (i) := (a.low (A.plan.base i)).mono (by omega : 20*(n+1) ≤ 23*(n+1))
  have t := a.centers
  refine ⟨⟨fun i => ?_,fun i => ?_,fun i => ?_⟩,fun i => ?_,fun i => ?_⟩
  · exact (u i).balanced (u (turn i)) (u (prev i)) (t i) agree (by omega) (k.inner i)
  · exact (((t i).turn (t (turn i)) (t (prev i))).pos agree (by omega)).mp (k.inside i)
  · exact (((u i).turn (t i) (t (prev i))).pos agree (by omega)).mp (k.sector i)
  · exact (((u i).turn (t i) (t (turn i))).pos agree (by omega)).mp (k.away i)
  exact (((u (prev i)).turn (t i) (t (turn i))).pos agree (by omega)).mp (k.endpos i)

theorem bent (k : A.Folded (X d) (pos d) D.H (D.low X pos d)) :
    A.Folded (X d') (pos d') D.H (D.low X pos d') := by
  constructor
  · intro v
    let m := A.plates.march
    exact (((a.low v).turn (a.low (m v)) (a.low (m (m v)))).ne
      (Twin.zero 0) agree (by omega)).mp (k.join v)
  intro x
  have t (z) := (a.low (x,0)).turn (a.low (x,1))
    ((a.view (A.point z)).mono (by omega))
  have k0 (z) := (Twin.fixed a.data.height).sub (a.base (A.point z)).2.2
  let j := A.along (A.along x)
  have e := ((t j).mul (k0 x)).sub ((t x).mul (k0 j))
  exact (e.ne (Twin.zero 0) agree (by omega)).mp (k.base x)

theorem staged (k : D.Staged X pos S h ν d r) : D.Staged X pos S h' ν' d' r' := by
  exact ⟨(a.opening.pos agree (by omega)).mp k.positive,
    (a.opening.lt (Twin.one 0) agree (by omega)).mp k.small,
    a.safe agree k.rails,
    k.strips.twin (fun i => (a.low i).mono (by omega : 20*(n+1) ≤ 512*(n+1))) a.lifted
      agree (by omega),
    a.ring agree k.ring,a.bent agree k.bent⟩

end TwinRoof
end VertexDecision.Cap.Pins.Parameters
