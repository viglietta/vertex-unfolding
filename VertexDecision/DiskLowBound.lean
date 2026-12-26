import VertexDecision.DiskLow

noncomputable section
namespace VertexDecision.Cap.Plates
open scoped Classical
variable {U K B R : Type} (A : Plates U K B R)

theorem late_unique {x y : Token R} (e : A.low x = A.low y)
    (late : 2 ≤ (A.low x).2.val) : x = y := by
  obtain ⟨a,i⟩ := x
  obtain ⟨b,j⟩ := y
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases kinds j with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [low] at e late ⊢ <;> exact e

theorem strip_late [Fintype R] (full : Function.Surjective A.point)
    (v : Belt R) (late : 2 ≤ v.2.val) :
    Few (fun s => (A.stripPlan full).base s = v) 3 := by
  have one : Few (fun z => A.low z = v) 1 := by
    apply Few.one
    intro x y p q
    exact A.late_unique (p.trans q.symm) (by rw [p]; exact late)
  apply one.fiber (m:=3) (A.blocksCyclic full).vertex (fun _ g => g)
  intro z
  exact ((A.blocksCyclic full).small z).of_imp (fun _ t => t.2)

end VertexDecision.Cap.Plates

namespace VertexDecision.Cap.Pins
open Outline
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)
    (special : A.WallIndex) {r : A.Tile} (sel : Nonroot r → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)

local notation "usage" => A.strip.shellUses special sel order chart A.stripBase A.tile_count
local notation "adj" => A.strip.shellEdge special sel order chart A.stripBase A.tile_count

omit [Fintype U] [Fintype K] in
theorem strip_low_roof (v : Low (R:=R)) :
    Few (fun f => A.strip.holds special sel order f (.inl v)) 25 := by
  by_cases e : v = A.plates.key
  · subst v
    exact (A.strip.low_short special sel order _
      (A.plates.strip_late A.visible A.plates.key (by exact le_rfl))).weaken (by decide)
  have eq := congrFun (A.plates.strip_boundary A.visible) (some ⟨v,e⟩)
  exact A.strip.low_regular special sel order v (A.plates.strip_visits A.visible v) ⟨v,e⟩ eq

theorem strip_low_total {k : ℕ} (v : Low (R:=R))
    (bound : Few (fun f => A.strip.holds special sel order f (.inl v)) k) :
    Few (fun f => usage f (.inl (.inl (.inl v)))) (k+2) := by
  let D := A.strip.deck special sel order chart A.tile_count A.stripBase
  have q : Few (fun f => Walls.uses D A.stripBase f (.inl (.inl (.inl v)))) (k+2) := by
    apply Few.split (n:=k+0) (m:=0+2)
    · apply Few.split
      · exact bound
      · apply Few.none
        rintro ⟨e,f⟩ ⟨j|j,_,b⟩ <;> simp [Glue.place,mount] at b
    exact Few.split (Few.none (fun _ t => t)) (D.top_bound _)
  exact q.inject (shellEquiv special sel).symm (fun _ g => g)
    (fun _ _ _ _ e => (shellEquiv special sel).symm.injective e)

theorem strip_low_incident (v : Low (R:=R)) :
    Few (fun f => usage f (.inl (.inl (.inl v)))) 27 :=
  A.strip_low_total special sel order chart v (A.strip_low_roof special sel order v)

theorem strip_late_incident (v : Low (R:=R)) (late : 2 ≤ v.2.val) :
    Few (fun f => usage f (.inl (.inl (.inl v)))) 16 :=
  A.strip_low_total special sel order chart v
    (A.strip.low_short special sel order v (A.plates.strip_late A.visible v late))

theorem strip_low_degree {p : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel → Flare.V3}
    (good : A.strip.Installed special sel order A.stripBase A.tile_count chart p)
    (v : Low (R:=R)) :
    Flags.mass (adj (.inl (.inl (.inl v)))) ≤ 27 := by
  rw [neighbors (A.strip_generated special sel order chart good)]
  exact Few.mass.mp (A.strip_low_incident special sel order chart v)

theorem strip_late_degree {p : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel → Flare.V3}
    (good : A.strip.Installed special sel order A.stripBase A.tile_count chart p)
    (v : Low (R:=R)) (late : 2 ≤ v.2.val) :
    Flags.mass (adj (.inl (.inl (.inl v)))) ≤ 16 := by
  rw [neighbors (A.strip_generated special sel order chart good)]
  exact Few.mass.mp (A.strip_late_incident special sel order chart v late)

end VertexDecision.Cap.Pins
