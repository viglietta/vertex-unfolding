import VertexDecision.UniversalRoofCanvas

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

def Touch (b : Batch Disk) (g : Disk → Fin 3) (z : Face → Point → V2)
    (i j : Face) := ∃ v, StrictTree.Link (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) z i j v ∧
      c.shade b g z i ∩ c.shade b g z j = {z i v}

def Correct (b : Batch Disk) (g : Disk → Fin 3) (z : Face → Point → V2)
    (T : StrictTree.Tree Face) (i j : Face) :=
  (T.adj i j → c.Touch b g z i j) ∧
    (¬T.adj i j → Disjoint (c.shade b g z i) (c.shade b g z j))

theorem correct_flip {b : Batch Disk} {g : Disk → Fin 3} {z : Face → Point → V2}
    {T : StrictTree.Tree Face} {i j : Face} (a : c.Correct b g z T i j) :
    c.Correct b g z T j i := by
  constructor
  · intro e
    obtain ⟨v,⟨u,w,t⟩,m⟩ := a.1 (Or.symm e)
    exact ⟨v,⟨w,u,t.symm⟩,by rw [Set.inter_comm,m,t]⟩
  exact fun n => (a.2 (fun e => n (Or.symm e))).symm

theorem panels_ok {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D)
    (T : StrictTree.Tree U) (d e : Disk) (i j : ShortBand.Panel)
    (ne : (d,i) ≠ (e,j)) :
    c.Correct b g (c.canvas a b g W P D) (ShortBand.Profile.Roof.tree (s.dock (exact_tree _ _ _ _ c.ready.spans) Cut b) (c.counter slots) T) (.inr (d,i)) (.inr (e,j)) := by
  unfold Correct Touch
  rw [ShortBand.Profile.Roof.side_adj,c.plate_view,c.plate_view]
  by_cases eq : d = e
  · subst e
    have n : i ≠ j := fun e => ne (by rw [e])
    have k := h.route d i j n
    constructor
    · intro link
      obtain ⟨v,⟨a,w,t⟩,m⟩ := k.1 link.2
      exact ⟨Outline.shortPoint c.sel b.sort d v,⟨⟨v,a,rfl⟩,⟨v,w,rfl⟩,
        by rw [at_disk,at_disk,t]⟩,by rw [at_disk]; exact m⟩
    exact fun no => k.2 fun e => no ⟨rfl,e⟩
  exact ⟨fun k => (eq k.1).elim,fun _ => h.gap _ _ eq _ _⟩

theorem canvas_paths (b : Batch Disk) (slots : ∀ d, Req d → ShortBand.Index)
    (s : Seats Graph) (T : StrictTree.Tree U) : Outline.ShortFollows (ShortBand.Profile.Roof.tree (s.dock (exact_tree _ _ _ _ c.ready.spans) Cut b) (c.counter slots) T) := by
  intro d
  exact ⟨_,fun i j e => ((ShortBand.Profile.Roof.side_adj _ _ _ _ _).mp e).2⟩

end
end VertexDecision.Cap.Pins.StripCore

