import VertexDecision.UniversalRoofBase

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection Branches Cap.Links
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option Elab.async false
set_option maxRecDepth 4096

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore) [plan : JointPlan c]
local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Wire" => SurfaceE A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Peg" => c.shortPin plan.chart
local notation "Core" => CoreF U A.WallIndex c.sel
local notation "Graph" => A.strip.structureGraph A.sideLabel c.G c.sel c.order
local notation "Req" => A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which
local notation "Body" => A.FinalFaces c.sel
local notation "Face" => ShortF U A.WallIndex c.sel
local notation "Point" => ShortV (Low (R:=R)) A.WallIndex A.Bottom c.sel

theorem across {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) {i j : Core} (sep : c.sectionOf i ≠ c.sectionOf j) :
    Disjoint (c.shade b g (c.canvas a b g W P D) (.inl i)) (c.shade b g (c.canvas a b g W P D) (.inl j)) := by
  rw [c.wall_view h,c.wall_view h]
  exact (h.wires _ _ sep).mono (Set.image_mono (c.supply_zone a i))
    (Set.image_mono (c.supply_zone a j))

theorem core_match (b : Batch Disk) (slots : ∀ d, Req d → ShortBand.Index)
    (s : Seats Graph) (T : StrictTree.Tree U) {i j : Core}
    (adj : (ShortBand.Profile.Roof.tree (s.dock (exact_tree _ _ _ _ c.ready.spans) Cut b) (c.counter slots) T).adj (.inl i) (.inl j)) : c.sectionOf i = Cut ∧ c.sectionOf j = Cut := by
  constructor
  · by_contra ne
    have z := ShortBand.Profile.Roof.extra (s.dock (exact_tree _ _ _ _ c.ready.spans) Cut b) (c.counter slots) T j ne
    apply z
    rw [← c.secondary i ne]
    exact Or.symm adj
  by_contra ne
  have z := ShortBand.Profile.Roof.extra (s.dock (exact_tree _ _ _ _ c.ready.spans) Cut b) (c.counter slots) T i ne
  apply z
  rw [← c.secondary j ne]
  exact adj

theorem core_ok {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (inj : Function.Injective c.p) {T : StrictTree.Tree U}
    (base : Founded A T) (i j : Core) (ne : i ≠ j) :
    c.Correct b g (c.canvas a b g W P D) (ShortBand.Profile.Roof.tree (s.dock (exact_tree _ _ _ _ c.ready.spans) Cut b) (c.counter slots) T) (.inl i) (.inl j) := by
  by_cases e : c.sectionOf i = c.sectionOf j
  · by_cases k : c.sectionOf i = Cut
    · obtain ⟨v,rfl⟩ := c.primary i k
      obtain ⟨w,rfl⟩ := c.primary j (e.symm.trans k)
      have iff := ShortBand.Profile.Roof.floor_match (s.dock (exact_tree _ _ _ _ c.ready.spans) Cut b) (c.counter slots) T v w
      exact ⟨fun adj => c.opened h inj base v w (iff.mp adj),
        fun sep => c.unmixed h base v w (fun l => ne (congrArg _ l)) (fun u => sep (iff.mpr u))⟩
    exact (ne ((c.secondary i k).trans ((congrArg Shell.filler e).trans
      (c.secondary j (e.symm.trans_ne k)).symm))).elim
  refine ⟨fun adj => ?_,fun _ => c.across h e⟩
  have z := c.core_match b slots s T adj
  exact (e (z.1.trans z.2.symm)).elim

theorem assembled_exact {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (assigned : c.Assigned b g slots) (inj : Function.Injective c.p)
    {T : StrictTree.Tree U} (base : Founded A T) : StrictTree.Exact (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (c.canvas a b g W P D) (ShortBand.Profile.Roof.tree (s.dock (exact_tree _ _ _ _ c.ready.spans) Cut b) (c.counter slots) T) := by
  rintro (i|⟨d,i⟩) (j|⟨e,j⟩) ne
  · exact c.core_ok h inj base i j (fun k => ne (congrArg _ k))
  · exact c.cross_ok h assigned inj T i e j
  · exact c.correct_flip (c.cross_ok h assigned inj T j d i)
  exact c.panels_ok h T d e i j (fun k => ne (congrArg _ k))

end
end VertexDecision.Cap.Pins.StripCore

