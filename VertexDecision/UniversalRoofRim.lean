import VertexDecision.UniversalRoofRecord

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

omit [Fintype R] [Fintype U] [Fintype K] in
theorem root_ne (privateStart : ∀ k, A.pin k ≠ A.plates.start) (k : K) (j : Bool) :
    A.point (A.pin (.inl k)) ≠ A.point (rootPin A j) := by
  have z (w) : A.pin w ≠ rootPin A j := by
    cases j
    · exact privateStart w
    exact A.free w
  intro h
  obtain ⟨i,⟨_,eq⟩|⟨_,eq⟩⟩ := A.pair _ _ (z _) h <;> exact z _ eq.symm

theorem all_rims {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (assigned : c.Assigned b g slots) (inj : Function.Injective c.p)
    (privateStart : ∀ k, A.pin k ≠ A.plates.start) :
    c.ShortUsesRims (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (c.canvas a b g W P D) slots := by
  obtain ⟨T,t⟩ := found A
  intro x
  have q := c.classify h assigned inj t x
  by_cases p : ∃ d j, x = socket c.sel d j
  · obtain ⟨d,k,rfl⟩ := p
    refine .inr ⟨d,k,rfl,?_⟩
    intro i j z
    rcases q i j z with ⟨_,e,_⟩|⟨_,e,_⟩|⟨f,w,e,r⟩
    · contradiction
    · contradiction
    obtain ⟨a,u⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj e))
    subst f
    exact ⟨w,a.symm,r⟩
  left
  by_cases pin : ∃ k : K, x = .inr (A.point (A.pin (.inl k)))
  · obtain ⟨k,rfl⟩ := pin
    refine ⟨c.bottom (A.graph.left k),?_⟩
    intro i j z
    rcases q i j z with ⟨l,e,r⟩|⟨w,e,_⟩|⟨_,_,e,_⟩
    · obtain rfl := A.left_inj (Sum.inr.inj e)
      exact r.imp (fun a => a.1.symm) (fun a => a.1.symm)
    · exact (root_ne privateStart k w (Sum.inr.inj e)).elim
    contradiction
  refine ⟨c.bottom (A.owner A.root),?_⟩
  intro i j z
  rcases q i j z with ⟨k,e,_⟩|⟨_,_,r⟩|⟨d,w,e,_⟩
  · exact (pin ⟨_,e⟩).elim
  · exact r.imp (fun a => a.1.symm) (fun a => a.1.symm)
  exact (p ⟨_,_,e⟩).elim

end
end VertexDecision.Cap.Pins.StripCore

