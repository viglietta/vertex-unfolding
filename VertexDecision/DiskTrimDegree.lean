import VertexDecision.DiskCore
import VertexDecision.DiskTrimBounds
import VertexDecision.DiskTrimMapLinks

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)
    (special : A.WallIndex) {r : A.Tile} (sel : Nonroot r → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)

local notation "Disk" => UnitDisk A.WallIndex sel
local notation "Face" => TrimF U A.WallIndex sel
local notation "Pt" => TrimV (Low (R:=R)) A.WallIndex A.Bottom sel
local notation "uses" => A.strip.trimUses special sel order chart A.stripBase A.tile_count

theorem trim_incident (g : Disk → Fin 3) (pr : A.strip.Priority special sel order chart g)
    (v : Pt) : Few (fun f => uses g f v) 27 := by
  rcases v with ((x|⟨i,d⟩)|b)|⟨d,i⟩
  · exact A.strip.trim_old special sel order chart A.stripBase A.tile_count g (.inl (.inl x))
      (by intro d i k; cases k) (A.strip_core_low special sel order (standard sel) x)
  · exact A.strip.trim_high special sel order chart A.stripBase A.tile_count g pr i d
  · exact A.strip.trim_old special sel order chart A.stripBase A.tile_count g (.inr b)
      (by intro d i k; cases k)
      ((A.strip_core_bottom special sel order (standard sel) b).weaken (by decide))
  exact (A.strip.trim_inner special sel order chart A.stripBase A.tile_count g d i).weaken (by decide)

theorem trim_degree (g : Disk → Fin 3) (pr : A.strip.Priority special sel order chart g)
    {p : Pt → V3} {s : Face → V3 → Prop} {adj : Pt → Pt → Prop}
    (h : PolyhedralSphere s p (uses g) adj) (v : Pt) : Flags.mass (adj v) ≤ 27 := by
  rw [neighbors h]
  exact Few.mass.mp (A.trim_incident special sel order chart g pr v)

private theorem transfer {X : Type} {a b : Fintype X} {m : ℕ} {p : X → Prop}
    (h : @Flags.mass X a p ≤ m) : @Flags.mass X b p ≤ m := by
  rwa [Subsingleton.elim b a]

theorem trim_design (rim : Bool → A.WallIndex → Fin 3)
    (which : Ordinary A.WallIndex sel → Row → Bool → Bool) (n : ℕ)
    (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n) :
    ∃ (g : Disk → Fin 3)
      (f : ∀ d, A.strip.Requests special rim sel order which d → Trim.Index),
      (∀ d, Function.Injective (f d) ∧ ∀ e,
        let k := (A.strip.visit special rim sel order which e.val).1
        chart d (Trim.orig (g d) (f d e)) = k ∧
        chart d (Trim.orig (g d) (Trim.next (f d e))) = k) ∧
      (∀ t, Flags.mass (uses g t) ≤ max n 8) ∧
      (∀ v, Flags.mass (fun t => uses g t v) ≤ 27) ∧
      (∀ (s : Face → V3 → Prop) (p : Pt → V3) (adj : Pt → Pt → Prop),
        PolyhedralSphere s p (uses g) adj → ∀ v, Flags.mass (adj v) ≤ 27) := by
  obtain ⟨g,f,pr,w⟩ := A.strip.trim_plan special sel order chart rim which
  refine ⟨g,f,w,?_,fun v => Few.mass.mp (A.trim_incident special sel order chart g pr v),
    fun _ _ _ h v => A.trim_degree special sel order chart g pr h v⟩
  exact fun t => transfer (A.strip.trim_size special sel order chart A.stripBase A.tile_count g n plates t)

end
end VertexDecision.Cap.Pins
