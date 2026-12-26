import VertexDecision.FrameInvariant
import VertexDecision.TenLift
import VertexDecision.DiskBudget

namespace VertexDecision.Variants
open Flare FrameRecover

variable {F V : Type} [Fintype F] [Fintype V] {u : F → V → Prop} {a : V → V → Prop}
    {p : V → V3} {x : V → ETR.Point} {r : ℝ}

def JointLayout (p : V → V3) (u : F → V → Prop) (a : V → V → Prop) : Prop :=
  ∃ (D : Direction u a) (d : Frame F V), Faithful D d ∧ Witness p u d

theorem one_layout {yes : Prop}
    (h : PolyhedralSphere (FaceOn (ETR.spatial ∘ x) u) (ETR.spatial ∘ x) u a)
    (hp : 0 < r) (eq : ETR.spatial ∘ x = Dilation.mul r p)
    (readback : ∀ d : Development (FaceOn p u), d.connected → yes) :
    (∀ d : Development (FaceOn (ETR.spatial ∘ x) u), d.connected → yes) ∧
    ((yes → JointLayout p u a) → ∀ (E : Direction u a) (e : Frame F V),
        Faithful E e → ∀ policy, Unfolds policy e (ETR.spatial ∘ x) u ↔ yes) := by
  have undo : Dilation.mul r⁻¹ (ETR.spatial ∘ x) = p := by
    rw [eq]; exact funext fun _ => inv_smul_smul₀ hp.ne' _
  have back : ∀ v : Development (FaceOn (Dilation.mul r⁻¹ (ETR.spatial ∘ x)) u),
      v.connected → yes := by rwa [undo]
  have neg : ∀ d : Development (FaceOn (ETR.spatial ∘ x) u), d.connected → yes :=
    fun d conn => back (Dilation.carry (inv_pos.mpr hp) d) conn
  refine ⟨neg,?_⟩
  intro build E e g policy
  refine ⟨fun ⟨d,c,_⟩ => neg d c,?_⟩
  intro ok
  obtain ⟨D,d,c,w⟩ := build ok
  exact FrameInvariant.change_frame h c g policy
    ((scaled_variants hp eq h.distinct (fun _ => w) readback policy).mpr ok)

end VertexDecision.Variants

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection Variants FrameRecover
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {P : A.Ancestry} {C : R → Tilt.P2} {w : U → ℝ}
    {I J : Type} [Fintype I] {m : ℕ}

theorem Prototype.ten (h : Prototype P C w)
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ 10)
    (L : ℝ) (t : Ten.Reference I J) (enough : t.length ≤ m+3)
    (extract : A.Paper (Tilt.real2 ∘ C) → t.physical m) :
    ∃ (c : A.StripCore) (b : Batch (UnitDisk A.WallIndex c.sel))
      (x : A.FinalVertices c.sel → ETR.Point) (a : ℕ),
      let p := install c.sel c.p b
      let y := ETR.spatial ∘ x
      let u := c.uses b
      let g := c.adj b
      8*(L+4*c.L) ≤ c.t ∧ c.Scheduled c.allowance b ∧ 0 < a ∧ y = Dilation.mul (a:ℝ) p ∧
      PolyhedralSphere (FaceOn y u) y u g ∧
      (∀ f, Flags.mass (u f) ≤ 10) ∧ (∀ v, Flags.mass (g v) ≤ 28) ∧
      (∀ i : UnitDisk A.WallIndex c.sel, Flags.mass (g (.inl (.inr (i,none)))) = 28) ∧
      (∀ i o z, ∃ (r : DiskStrict.Walk b c.M i o z) (q : DiskSection.Index → V2), r.Clearance q) ∧
      (∀ d : Development (FaceOn y u), d.connected → t.exact) ∧
      ((t.exact → JointLayout p u g) → ∀ (E : Direction u g) e, Faithful E e →
          ∀ policy, Unfolds policy e y u ↔ t.exact) := by
  obtain ⟨c,metric,large,shell⟩ := h.strip_shell privateStart 10 plates L
  obtain ⟨b,x,a,sched,pos,eq,valid,_⟩ := shell c.allowance
  refine ⟨c,b,x,a,large,sched,pos,eq,valid.1,valid.2.1,valid.2.2.1,valid.2.2.2.1,
    sched.clearance (StripCore.allowance_bounds c).2,?_⟩
  apply one_layout valid.1 (r:=(a:ℝ)) (by exact_mod_cast pos) eq
  exact fun d conn => t.solve enough (extract (c.paper_of_shell metric b pos eq valid d conn))

end
end VertexDecision.Cap.Pins
