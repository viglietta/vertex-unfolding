import VertexDecision.RimNoncrossing

noncomputable section
namespace VertexDecision.DiskSection.Seats
open Flare Cap Cap.Links DiskMap
open scoped Classical

variable {D U E : Type}

def readAfter (rank : D → Fin 3 → Shell.Core U E → ℕ) : Reading U E D :=
  fun d k f => match f with
    | .inl c => 28 + rank d k c
    | .inr (_,_,i) => i.val

theorem readAfter_cut (rank : D → Fin 3 → Shell.Core U E → ℕ) (b : Batch D) :
    CutRanks b (readAfter rank) where
  increasing d k _ _ h := (reserve_lt ((b.sort d).symm k) _ _).mpr h
  following d k i f :=
    lt_of_lt_of_le (reserve ((b.sort d).symm k) i).isLt (Nat.le_add_right 28 (rank d k f))

variable {G : Links D E} {r : Seats G} {s : E}
    {M q t : ℝ} {rank : D → ℝ} {b : Batch D}
    {K : Subfield ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3}

theorem arranged_at [Fintype D] (kit : Kit M q t K walls rim rank b r s)
    (order : D → Fin 3 → Shell.Core U E → ℕ) {n : ℕ} {W : D → V3}
    (plan : kit.stock.Schedule n W) :
    ∃ a : Seats G, ∃ ka : Kit M q t K walls rim rank b a s,
      a.atRim = r.atRim ∧ a.point rim = r.point rim ∧ ka.stock.Schedule n W ∧
      a.Nonalternating s b (readAfter order) ∧
      a.Nonalternating s {b with W := W} (readAfter order) := by
  let ρ := readAfter order
  let u := r.priority s ρ
  let a := r.reversePlan u
  have nested : a.Nested (a.priority s ρ) := r.reverse_nested u
  exact ⟨a,kit.reordered u,rfl,rfl,(kit.reorder_schedule u n W).mpr plan,
    no_alternation (readAfter_cut order b) nested,
    no_alternation (readAfter_cut order {b with W := W}) nested⟩

end VertexDecision.DiskSection.Seats

namespace VertexDecision.Cap.Outline
open Flare DiskSection Links
open scoped Classical

variable {V T P B U : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable {order : Ordinary P sel → Bool}
variable [Fintype P] [Fintype T] [Fintype U]
variable {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
variable {pos : CoreV V P B sel → V3}
variable {slotEnd : Bool → P → Fin 3} {which : Ordinary P sel → Row → Bool → Bool}
variable {G : Links T (Nonroot r)}
variable {M q t δ : ℝ} {K : Subfield ℝ} {rank : UnitDisk P sel → ℝ}

local notation "Req" => End (SurfaceE P sel)
local notation "Graph" => L.structureGraph special G sel order
local notation "addr" => L.assigned special slotEnd sel order which
local notation "Core" => L.coreFace special sel order C count pos
local notation "Cut" => splitEdge special sel
local notation "Pins" => L.pin special sel order pos slotEnd which

theorem Parameters.rim_pairs (p : L.Parameters special sel order C count pos slotEnd which G
    M q t δ K rank) (b : Batch (UnitDisk P sel))
    (valid : b.Valid M q Core (rimPos sel pos) rank)
    (reading : UnitDisk P sel → Fin 3 → Shell.Core U (SurfaceE P sel) → ℕ) :
    ∃ a : Seats Graph,
      (∀ u : Req, (a.atRim u,(Graph).port u) = addr u.1 u.2) ∧
      a.point (rimPos sel pos) = Pins ∧ a.supports Core (rimPos sel pos) Cut M ∧
      a.Nonalternating Cut b (Seats.readAfter reading) ∧
      ∀ d k f g, a.pair Cut b d k f g →
        b.faces Core f (rimPos sel pos d k) ∧ b.faces Core g (rimPos sel pos d k) := by
  let ρ := Seats.readAfter reading
  let ord (u : Req) := ρ ((Graph).port u) (addr u.1 u.2).1
    (.inl (Seats.exterior Cut u))
  obtain ⟨a,nested,loc,atp,_⟩ := L.allocate_nested special sel order slotEnd which G p.hits ord
  have s : a.supports Core (rimPos sel pos) Cut M := by
    unfold Seats.supports
    rw [atp]
    exact p.supports
  have e : a.priority Cut ρ = ord := by
    funext u
    unfold Seats.priority ord
    rw [← loc]
  have non : a.Nonalternating Cut b ρ := Seats.no_alternation (Seats.readAfter_cut reading b)
    (by rw [e]; exact nested)
  refine ⟨a,loc,atp _,s,non,fun _ _ _ _ h => Seats.pair_on valid s ?_ ?_ h⟩
  · rw [atp]
    exact L.first_entry special sel order C count pos slotEnd which (p.ends false)
  · rw [atp]
    exact L.last_entry special sel order C count pos slotEnd which (p.ends true)

end VertexDecision.Cap.Outline
