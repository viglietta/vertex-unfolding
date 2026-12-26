import VertexDecision.UniversalSweepMenu
import VertexDecision.UniversalFabricSeat

noncomputable section
namespace VertexDecision.Universal.Fabric.Wide
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
open Decor (Weld Rims Sound)
open Tilt
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Type} {D : Board F} {u : ℤ} {i : F} {L : ℚ} {flag : F → Bool}
    {flip : Weld D → Bool}

structure Outline (D : Board F) (u : ℤ) (i : F) where
  rim : List V2
  origin : V2
  rich : Lock.Plate.Perimeter rim
  zero : 0 ∈ Lock.Plate.corners rim
  bound : rim.length ≤ 13
  core : ∀ x ∈ D.corners i, atCorner origin (unit u)⁻¹ x ∈ convexHull ℝ (Lock.Plate.corners rim)
  prior : ∀ x, (i,x) ∈ Exclusive.slots D.pins → atCorner origin (unit u)⁻¹ x ∈ Lock.Plate.corners rim

def sheet (b : Links D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
    (sense : F → Bool) (rest : ∀ i, flag i = false → Outline D u i) (i : F) :
    Outline D u i := by
  by_cases h : flag i = true
  · let d := b.part i h
    refine ⟨d.points (sense i) L,d.start,precise d.edge _ big,?_,?_,d.core _ big hu,
      fun x hx => d.prior _ big hu (b.picked i h x hx)⟩
    · rw [Packet.points,coords d.edge _ big]
      exact ⟨2,zero _ _ _⟩
    rw [Packet.points,List.length_map,size]; decide
  exact rest i (Bool.eq_false_iff.mpr h)

theorem live (b : Links D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
    (sense : F → Bool) (rest : ∀ i, flag i = false → Outline D u i) (i : F) (h : flag i = true) :
    (sheet b hu big sense rest i).rim = (b.part i h).points (sense i) L ∧
    (sheet b hu big sense rest i).origin = (b.part i h).start := by
  simp [sheet,h]

def rims (b : Links D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
    (sense : F → Bool) (rest : ∀ i, flag i = false → Outline D u i)
    (a : Sound D) (t : D.graph.Tree) (c : Exclusive.Clear D.pins)
    (flip : Weld D → Bool) (run : ∀ w, flag (Decor.main flip w false) = true) :
    Rims flip where
  rim i := (sheet b hu big sense rest i).rim
  rich i := (sheet b hu big sense rest i).rich
  old i := atCorner (sheet b hu big sense rest i).origin (unit u)⁻¹
  side w j := b.side sense L (Decor.main flip w false) (Decor.anchor a w) j
  inject _ := inject hu _
  prior q h := by
    constructor
    · exact (sheet b hu big sense rest _).prior _ (Exclusive.slot_iff.mpr ⟨q,h,.inl rfl⟩)
    exact (sheet b hu big sense rest _).prior _ (Exclusive.slot_iff.mpr ⟨q,h,.inr rfl⟩)
  present w j := by
    rw [(live b hu big sense rest _ (run w)).1,Links.side,dite_eq_left (run w)]
    exact Packet.present _ _ _ _ _
  clear w j x hx := by
    rw [(live b hu big sense rest _ (run w)).2,Links.side,dite_eq_left (run w)]
    exact (b.part _ (run w)).clear _ big hu _ _ (b.picked _ (run w) _ hx)
  separate w v j k e eq := by
    have hw := anchor_slot a flip w false
    have hv := anchor_slot a flip v false
    rw [e] at hw eq
    rw [Links.side,Links.side,dite_eq_left (run v),dite_eq_left (run v)] at eq
    obtain ⟨h,rfl⟩ := (b.part _ (run v)).separate _ big
      (b.picked _ (run v) _ hw) (b.picked _ (run v) _ hv) eq
    have p := Decor.anchors a t c flip (a₁:=(w,false)) (a₂:=(v,false)) (Prod.ext e h)
    exact ⟨congrArg Prod.fst p,rfl⟩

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
  ∀ w, let z := sheet b hu big sense rest (Decor.main flip w true)
       ∀ x ∈ template, embed (aligned b sense a run w)
         (atCorner z.origin (unit u)⁻¹ (Decor.anchor a w)) (factor L) x ∈
         convexHull ℝ (Lock.Plate.corners z.rim)

theorem connector (w : Weld D) :
    let r := rims b hu big sense rest a t c flip run
    ∀ x ∈ Stock.shown L 0 (.inl false),
      embed (aligned b sense a run w) (r.old (Decor.main flip w false) (Decor.anchor a w))
        (factor L) x ∈ Lock.Plate.corners (r.rim (Decor.main flip w false)) := by
  intro r x hx
  rw [Stock.Built.body] at hx
  obtain ⟨i,rfl⟩ := hx
  let v := Decor.main flip w false
  change embed _ (atCorner (sheet b hu big sense rest v).origin (unit u)⁻¹ _)
    _ _ ∈ Lock.Plate.corners (sheet b hu big sense rest v).rim
  obtain ⟨e,f⟩ := live b hu big sense rest v (run w)
  rw [e,f,← Stock.base_real]
  exact (b.part _ (run w)).full (sense v) hu big
    (b.picked _ (run w) _ (anchor_slot a flip w false)) i

theorem branch (w : Weld D) (j : Bool) :
    let r := rims b hu big sense rest a t c flip run
    r.side w j = embed (aligned b sense a run w)
      (r.old (Decor.main flip w false) (Decor.anchor a w)) (factor L) (real2 (Stock.sidePin L j)) := by
  intro r
  let v := Decor.main flip w false
  change b.side sense L v _ _ =
    embed _ (atCorner (sheet b hu big sense rest v).origin (unit u)⁻¹ _) _ _
  rw [Links.side,dite_eq_left (run w),(live b hu big sense rest v (run w)).2]
  exact (b.part _ (run w)).row_eq (sense v) hu big
    (b.picked _ (run w) _ (anchor_slot a flip w false)) j

def seating (roof : Holds b hu big sense rest a run (Stock.shown L 0 (.inl true))) :
    Decor.Seating (rims b hu big sense rest a t c flip run) a L where
  unit := (unit u)⁻¹
  pos := inv_pos.mpr (Lattice.unit_pos hu)
  offset i := (sheet b hu big sense rest i).origin
  old _ := rfl
  core i := (sheet b hu big sense rest i).core
  size _ := factor L
  good _ := reduced big
  frame := aligned b sense a run
  ends w j := by
    cases j
    · exact fun x hx => subset_convexHull ℝ _ (connector b hu big sense rest a t c run w x hx)
    exact roof w
  side := branch b hu big sense rest a t c run

end VertexDecision.Universal.Fabric.Wide
