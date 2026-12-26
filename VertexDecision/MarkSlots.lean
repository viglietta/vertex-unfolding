import VertexDecision.MarkTriangle
import VertexDecision.BankCompress

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open VertexDecision.Transverse
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

theorem wedge_fan {a b u : V2} (p : 0 < Cell.turn a b u)
    (hd : 0 < ν) (ed : ν < 1) : Cell.Fan (wedgePoint a b u ν) a b u := by
  have e : Cell.turn (wedgePoint a b u ν) a b = ν*Cell.turn a b u := by
    simp [wedgePoint,Cell.turn,det]; ring
  have g : Cell.turn (wedgePoint a b u ν) b u = (1-ν)*Cell.turn a b u/2 := by
    simp [wedgePoint,Cell.turn,det]; ring
  have m : Cell.turn (wedgePoint a b u ν) u a = (1-ν)*Cell.turn a b u/2 := by
    simp [wedgePoint,Cell.turn,det]; ring
  unfold Cell.Fan
  rw [e,g,m]
  exact ⟨mul_pos hd p,half_pos (mul_pos (sub_pos.mpr ed) p),
    half_pos (mul_pos (sub_pos.mpr ed) p)⟩

structure SmallRim (S : A.Design sel) (h ν : ℝ) (D : A.Parameters) (X : ℝ → A.Bottom → V2)
    (pos : ℝ → A.Bottom → V3) : Prop where
  positive : 0 < ν
  small : ν < 1
  slots : ∀ r, 0 ≤ r → r ≤ 1 → ∀ j, Small (D.rate j) h r
  ring : A.plan.RingPlan (D.low X pos 0) (D.centers X pos S ν 0)

theorem Prepared.small_rim (f : D.Prepared X pos S) (g : D.Built X pos δ w ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, D.SmallRim S h ν X pos := by
  filter_upwards [g.small] with h s
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ) < 1 from one_pos) :
    ∀ᶠ ν : ℝ in 𝓝 0, ν < 1).filter_mono le,
    (ring_opening f.centers.central).filter_mono le] with ν p m r
  exact ⟨p,m,s,r p⟩

theorem SmallRim.fan (a : D.SmallRim S h ν X pos)
    (rise : D.rises X pos d) (s : ∀ j, Small (D.rate j) h r)
    (ring : A.plan.RingPlan (D.low X pos d) (D.centers X pos S ν d)) (b : Bool) (p : A.WallIndex) :
    Cell.Fan (D.dips X pos S h ν d r (b,p)) (D.lifted X pos h r d b p false)
      (D.lifted X pos h r d b p true)
      (A.plan.wallHub A.plates.special (D.centers X pos S ν d) b p) :=
  wedge_fan (rise.slot_turn _ s ring.toHubs b p) a.positive a.small

theorem SmallRim.slotted (a : D.SmallRim S h ν X pos) (g : D.Built X pos δ w ε) :
    A.plan.Slotted A.plates.special (D.low X pos 0) (D.centers X pos S ν 0)
      (D.lifted X pos h 0 0) (D.dips X pos S h ν 0 0) := by
  have t := a.slots 0 le_rfl zero_le_one
  have y := (g.rising g.limit).1
  exact y.slotted _ t a.ring.toHubs (a.fan y t a.ring)

theorem peakRef (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (S : A.Design sel) (h ν d : ℝ) (i) :
    xy (D.platform X pos (fun _ => 1) S h ν d 0 i) =
    placeAt (D.low X pos d) (D.centers X pos S ν d)
      (D.lifted X pos h 0 d) (D.dips X pos S h ν d 0) i := by
  simp [platform,peakPos,realize,xy]

theorem SmallRim.triangles (a : D.SmallRim S h ν X pos) (g : D.Built X pos δ w ε)
    (f : D.Prepared X pos S) (dp : depth ≠ 0) :
    Triangles (D.reference X pos S h ν depth 0) := by
  have s := a.slotted g
  rintro (o|⟨m,c⟩)
  · have v (i) : D.reference X pos S h ν depth 0 (.inl o) i = highAt (D.centers X pos S ν 0)
        (D.lifted X pos h 0 0) (D.dips X pos S h ν 0 0) (i,o) :=
      D.peakRef X pos S h ν 0 (.inr (i,o))
    rw [v,v,v]
    exact s.high o
  let p := D.facePlan X pos (fun _ => 1) S h ν 0 0 originLift c
  apply p.uniform_tri _ (f.equal c) m dp
  apply Pattern.fan
  rw [peakRef,peakRef,peakRef]
  exact s.order c.val (S.order c)


end VertexDecision.Cap.Pins.Parameters
