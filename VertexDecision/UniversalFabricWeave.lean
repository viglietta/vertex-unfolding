import VertexDecision.UniversalFabricSelect

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

open Decor (Weld Rims Sound)
open VertexDecision.Array (Equation)

variable {F : Type} {D : Board F} {u : ℤ} {i : F} {L : ℚ} {flag : F → Bool}
    {flip : Weld D → Bool}

structure Outline (D : Board F) (u : ℤ) (i : F) where
  rim : List V2
  origin : V2
  rich : Lock.Plate.Perimeter rim
  zero : 0 ∈ Lock.Plate.corners rim
  bound : rim.length ≤ 10
  core : ∀ x ∈ D.corners i, atCorner origin (unit u)⁻¹ x ∈ convexHull ℝ (Lock.Plate.corners rim)
  prior : ∀ x, (i,x) ∈ Exclusive.slots D.pins → atCorner origin (unit u)⁻¹ x ∈ Lock.Plate.corners rim

structure Links (D : Board F) (u : ℤ) (flag : F → Bool) where
  part : ∀ i, flag i = true → Packet u (D.corners i)
  picked : ∀ i, flag i = true → ∀ x, (i,x) ∈ Exclusive.slots D.pins → x ∈ (D.corners i).take 2

def connectors {n m : ℕ} (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    Links (Wire.route u hu Q).board u Decor.active where
  part := packet
  picked := fun _ h _ => picked_slot h

def Links.sheet (b : Links D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
    (sense : F → Bool) (rest : ∀ i, flag i = false → Outline D u i) (i : F) :
    Outline D u i := by
  by_cases h : flag i = true
  · let d := b.part i h
    refine ⟨d.points (sense i) L,d.start,precise d.edge _ big,?_,?_,d.core _ big hu,
      fun x hx => d.prior _ big hu (b.picked i h x hx)⟩
    · rw [Packet.points,coords d.edge _ big]
      exact ⟨2,zero _ _ _⟩
    rw [Packet.points,List.length_map,size]
  exact rest i (Bool.eq_false_iff.mpr h)

theorem Links.active (b : Links D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
    (sense : F → Bool) (rest : ∀ i, flag i = false → Outline D u i) (i : F) (h : flag i = true) :
    (b.sheet hu big sense rest i).rim = (b.part i h).points (sense i) L ∧
    (b.sheet hu big sense rest i).origin = (b.part i h).start := by
  simp [sheet,h]

def Links.side (b : Links D u flag) (sense : F → Bool) (L : ℚ) (i : F) (x : XY) (j : Bool) :=
  if h : flag i = true then (b.part i h).side (sense i) L x j else 0

variable (a : Sound D) (run : ∀ w, flag (Decor.main flip w false) = true)

theorem anchor_slot (a : Sound D) (flip : Weld D → Bool) (w : Weld D) (b : Bool) :
    (Decor.main flip w b,Decor.anchor a w) ∈ Exclusive.slots D.pins := by
  rw [← Decor.incidence]
  exact Decor.used D _

def Links.rims (b : Links D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
    (sense : F → Bool) (rest : ∀ i, flag i = false → Outline D u i)
    (a : Sound D) (t : D.graph.Tree) (c : Exclusive.Clear D.pins)
    (flip : Weld D → Bool) (run : ∀ w, flag (Decor.main flip w false) = true) :
    Rims flip where
  rim i := (b.sheet hu big sense rest i).rim
  rich i := (b.sheet hu big sense rest i).rich
  old i := atCorner (b.sheet hu big sense rest i).origin (unit u)⁻¹
  side w j := b.side sense L (Decor.main flip w false) (Decor.anchor a w) j
  inject _ := inject hu _
  prior q h := by
    constructor
    · exact (b.sheet hu big sense rest _).prior _ (Exclusive.slot_iff.mpr ⟨q,h,.inl rfl⟩)
    exact (b.sheet hu big sense rest _).prior _ (Exclusive.slot_iff.mpr ⟨q,h,.inr rfl⟩)
  present w j := by
    rw [(b.active hu big sense rest _ (run w)).1,side,dite_eq_left (run w)]
    exact Packet.present _ _ _ _ _
  clear w j x hx := by
    rw [(b.active hu big sense rest _ (run w)).2,side,dite_eq_left (run w)]
    exact (b.part _ (run w)).clear _ big hu _ _ (b.picked _ (run w) _ hx)
  separate w v j k e eq := by
    have hw := anchor_slot a flip w false
    have hv := anchor_slot a flip v false
    rw [e] at hw eq
    rw [side,side,dite_eq_left (run v),dite_eq_left (run v)] at eq
    obtain ⟨h,rfl⟩ := (b.part _ (run v)).separate _ big
      (b.picked _ (run v) _ hw) (b.picked _ (run v) _ hv) eq
    have p := Decor.anchors a t c flip (a₁:=(w,false)) (a₂:=(v,false)) (Prod.ext e h)
    exact ⟨congrArg Prod.fst p,rfl⟩

def cable {n m : ℕ} (hu : 0 < u) (large : 10^9 ≤ u) (Q : Fin m → Equation (Fin n))
    (big : (40000:ℚ) ≤ L) (sense : Wire.Sheet u hu Q → Bool)
    (rest : ∀ i, Decor.active i = false → Outline (Wire.route u hu Q).board u i) :
    Rims (Decor.orient hu Q) :=
  (connectors hu Q).rims hu big sense rest (Decor.aligned hu Q) (Wire.tree hu large Q)
    (Exclusive.clear hu Q) _ (fun w => (Decor.roles hu Q w).1)

end VertexDecision.Universal.Fabric

