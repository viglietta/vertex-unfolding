import VertexDecision.StripCopy
import VertexDecision.JointSystem

noncomputable section
namespace VertexDecision.Ten
open ETR RealSystem RealSystem.Distance

structure Reference (I J : Type) [Fintype I] where
  relation : Formula I
  links : List J
  start : J → Table I
  finish : J → Table I
  coeff : ℕ
  box : ℕ
  weak : Circuit.Weak relation
  bits : Circuit.bits coeff relation

namespace Reference
variable {I J : Type} [Fintype I] (t : Reference I J)

def length := precision (Fintype.card I) t.relation.size t.coeff t.box (4*t.links.length)

def exact : Prop :=
  ∃ y, t.relation.eval y ∧ ∀ u ∈ t.links, read y (t.finish u) = read y (t.start u)

def physical (m : ℕ) : Prop :=
  ∃ x, t.relation.eval x ∧ Bounded x (2^t.box) ∧
    ∀ u ∈ t.links, Coupled m (read x (t.start u)) (read x (t.finish u))

theorem solve {m : ℕ} (enough : t.length ≤ m+3) (h : t.physical m) : t.exact := by
  obtain ⟨x,v,e,w⟩ := h
  exact synchronize t.relation t.weak t.bits v e t.links t.start t.finish enough w

end Reference
end VertexDecision.Ten

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection Variants
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "BatchAt" => Batch (UnitDisk A.WallIndex c.sel)
local notation "Pt" => A.FinalVertices c.sel
local notation "Face" => A.FinalFaces c.sel
local notation "Coord" => install c.sel c.p

variable {I J : Type} [Fintype I] {C : R → V2} {m : ℕ}

theorem ten (metric : A.congruent C (outlineFloor c.p))
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ 10)
    (B : ℝ) (t : Ten.Reference I J)
    (enough : t.length ≤ m+3)
    (extract : A.Paper C → t.physical m) :
    ∃ (b : BatchAt) (x : Pt → ETR.Point) (a : ℕ),
      c.Scheduled B b ∧ 0 < a ∧ ETR.spatial ∘ x = Dilation.mul (a:ℝ) (Coord b) ∧
      PolyhedralSphere (FaceOn (ETR.spatial ∘ x) (c.uses b))
        (ETR.spatial ∘ x) (c.uses b) (c.adj b) ∧
      (∀ f, Flags.mass (c.uses b f) ≤ 10) ∧
      (∀ v, Flags.mass (c.adj b v) ≤ 28) ∧
      (∀ d : Disk, Flags.mass (c.adj b (.inl (.inr (d,none)))) = 28) ∧
      (∀ frame : Frame Face Pt,
        (t.exact → Witness (Coord b) (c.uses b) frame) →
        ∀ policy : Policy, Unfolds policy frame (ETR.spatial ∘ x) (c.uses b) ↔ t.exact) := by
  obtain ⟨b,x,a,sched,pos,eq,h,_⟩ := c.descending_shell privateStart 10 plates B
  refine ⟨b,x,a,sched,pos,eq,h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro frame positive
  apply scaled_variants (a:=(a:ℝ)) (by exact_mod_cast pos) eq h.1.distinct positive
  intro d conn
  exact t.solve enough (extract (c.paper_of_shell metric b pos eq h d conn))

end
end VertexDecision.Cap.Pins.StripCore
