import VertexDecision.UniversalFabricLow
import VertexDecision.UniversalFabricIndexed
import VertexDecision.UniversalSpliceSeats

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

open Decor (Weld Rims Sound)
open Tilt

variable {F : Type} {D : Board F} {u : ℤ} {L : ℚ} {flag : F → Bool}
    {flip : Weld D → Bool}

namespace Links

variable (b : Links D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
    (sense : F → Bool) (rest : ∀ i, flag i = false → Outline D u i)
    (a : Sound D) (t : D.graph.Tree) (c : Exclusive.Clear D.pins)
    (run : ∀ w, flag (Decor.main flip w false) = true)

def aligned (w : Weld D) :=
  (b.part _ (run w)).axes (sense (Decor.main flip w false)) (Decor.anchor a w)

def Holds (b : Links D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
    (sense : F → Bool) (rest : ∀ i, flag i = false → Outline D u i)
    (a : Sound D) (run : ∀ w, flag (Decor.main flip w false) = true)
    (template : Set V2) : Prop :=
  ∀ w, let z := b.sheet hu big sense rest (Decor.main flip w true)
       ∀ x ∈ template, embed (b.aligned sense a run w)
         (atCorner z.origin (unit u)⁻¹ (Decor.anchor a w)) (factor L) x ∈
         convexHull ℝ (Lock.Plate.corners z.rim)

theorem connector (w : Weld D) :
    let r := b.rims hu big sense rest a t c flip run
    ∀ x ∈ Stock.shown L 0 (.inl false),
      embed (b.aligned sense a run w) (r.old (Decor.main flip w false) (Decor.anchor a w))
        (factor L) x ∈ Lock.Plate.corners (r.rim (Decor.main flip w false)) := by
  intro r x hx
  rw [Stock.Built.body] at hx
  obtain ⟨i,rfl⟩ := hx
  let v := Decor.main flip w false
  change embed _ (atCorner (b.sheet hu big sense rest v).origin (unit u)⁻¹ _)
    _ _ ∈ Lock.Plate.corners (b.sheet hu big sense rest v).rim
  obtain ⟨e,f⟩ := b.active hu big sense rest v (run w)
  rw [e,f,← Stock.base_real]
  exact (b.part _ (run w)).full (sense v) hu big
    (b.picked _ (run w) _ (anchor_slot a flip w false)) i

theorem branch (w : Weld D) (j : Bool) :
    let r := b.rims hu big sense rest a t c flip run
    r.side w j = embed (b.aligned sense a run w)
      (r.old (Decor.main flip w false) (Decor.anchor a w)) (factor L) (real2 (Stock.sidePin L j)) := by
  intro r
  let v := Decor.main flip w false
  change b.side sense L v _ _ =
    embed _ (atCorner (b.sheet hu big sense rest v).origin (unit u)⁻¹ _) _ _
  rw [side,dite_eq_left (run w),(b.active hu big sense rest v (run w)).2]
  exact (b.part _ (run w)).row_eq (sense v) hu big
    (b.picked _ (run w) _ (anchor_slot a flip w false)) j

def seating (roof : b.Holds hu big sense rest a run (Stock.shown L 0 (.inl true))) :
    Decor.Seating (b.rims hu big sense rest a t c flip run) a L where
  unit := (unit u)⁻¹
  pos := inv_pos.mpr (Lattice.unit_pos hu)
  offset i := (b.sheet hu big sense rest i).origin
  old _ := rfl
  core i := (b.sheet hu big sense rest i).core
  size _ := factor L
  good _ := reduced big
  frame := b.aligned sense a run
  ends w j := by
    cases j
    · exact fun x hx => subset_convexHull ℝ _ (b.connector hu big sense rest a t c run w x hx)
    exact roof w
  side := b.branch hu big sense rest a t c run

end Links

end VertexDecision.Universal.Fabric

