import VertexDecision.SlotGeneric
import VertexDecision.SimpleTiles

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Cell Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} (A : Pins U K R)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable [Fintype R] (δ : ℝ → ℝ) (w : U → ℝ)

structure Parameters where
  H : ℝ
  slope : ℝ
  target : Belt R → V2
  rate : Option A.WallIndex → ℝ

namespace Parameters
variable {A} (D : A.Parameters)

def low (d : ℝ) := A.pick (X d) (pos d) D.H D.slope D.target
def frame (d : ℝ) := A.walls (X d) (pos d) (D.low X pos d) D.H
def rises (d : ℝ) := A.plan.Rising (D.low X pos d) (D.frame X pos d) D.rate
  (A.planFoot (X d)) (A.planZ (pos d))

def lifted (h r d : ℝ) :=
  mouthAt A.plates.special (D.frame X pos d) D.rate h r

structure Exact : Prop where
  height : ScalarQ D.H
  offset : ScalarQ D.slope
  preset : ∀ v, ScalarQ (D.target v).1 ∧ ScalarQ (D.target v).2
  rate : ∀ j, ScalarQ (D.rate j)

structure Aligned (ε d : ℝ) : Prop where
  tall : ∀ b, (pos d b).2.2 + 1 < D.H
  openX : A.SpanX (X d)
  neat : A.Neat (X d) (D.low X pos d) ε
  speeds : ∀ j, (D.frame X pos d j).Regular ε (D.rate j)

structure Built (ε : ℝ) : Prop where
  family : A.UprightFamily X pos δ w
  exact : D.Exact
  nonzero : 0 < D.slope
  tiny : D.slope < ε
  slack : A.slack (X 0) w ε
  distinct : Function.Injective (fun v => (D.target v).1)
  shift : Varied (D.frame X pos 0) D.rate
  limit : D.Aligned X pos ε 0
  continuous : ∀ v, ContinuousAt (fun d => D.low X pos d v) 0
  keeps : ∀ᶠ d : ℝ in 𝓝[>] 0, D.Aligned X pos ε d
  safe : A.Safe (A.packed (X 0) (D.low X pos 0))

variable {D X pos w δ} {ε d : ℝ}

omit [Fintype R] in
theorem Built.positive (g : D.Built X pos δ w ε) : 0 < ε := g.nonzero.trans g.tiny

theorem Built.rising (g : D.Built X pos δ w ε) (h : D.Aligned X pos ε d) :
    D.rises X pos d ∧ ∀ j, sq2 (D.frame X pos d j).speed < ε^2 :=
  h.neat.rising h.openX g.nonzero g.positive h.tall D.rate h.speeds

omit [Fintype R] in
theorem Built.unique (g : D.Built X pos δ w ε) (d : ℝ) :
    Function.Injective (fun v => (D.low X pos d v).1) := by
  simpa only [low,pick_first] using g.distinct

theorem Built.rates (g : D.Built X pos δ w ε) (j) : 0 < D.rate j :=
  (g.limit.speeds j).pos g.positive ((g.rising g.limit).1.positive j)

theorem Built.small (g : D.Built X pos δ w ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r, 0 ≤ r → r ≤ 1 → ∀ j, Small (D.rate j) h r := by
  have t : ∀ᶠ h : ℝ in 𝓝 0, ∀ j, 4 * D.rate j * h < 1 := by
    refine eventually_all.mpr fun j => ?_
    have c : Continuous (fun h => 4 * D.rate j * h) := by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (show 4*D.rate j*0 < 1 by simp))
  filter_upwards [t.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h z p
  exact fun _ u v j => ⟨g.rates j,p,z j,u,v⟩

theorem Built.simple (g : D.Built X pos δ w ε) : A.plan.Simple := simple_tiles g.limit.neat.blocks

theorem Built.metric [Fintype U] (g : D.Built X pos δ w ε) :
    ∀ᶠ d : ℝ in 𝓝 0, ∀ v u, A.adjacent v u →
      sq3 (realize (δ d) D.H (D.low X pos d v) -
        realize (δ d) D.H (D.low X pos d (A.plates.march v))) < (w u-6*ε)^2 :=
  g.limit.neat.metric g.positive g.slack (by simpa only [g.family.limit] using g.family.varies.tendsto)
    tendsto_const_nhds g.continuous

theorem Built.ready (g : D.Built X pos δ w ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, A.Upright (X d) (pos d) (δ d) w ∧ D.rises X pos d ∧
      (ScalarQ d → A.Exact (X d) (pos d) (δ d) ∧
        ∀ v, ScalarQ (D.low X pos d v).1 ∧ ScalarQ (D.low X pos d v).2) := by
  filter_upwards [g.family.valid,g.family.exact,g.keeps] with d h k s
  exact ⟨h,(g.rising s).1,fun q => ⟨k q,pick_exact (k q) g.exact.height g.exact.offset
    g.exact.preset⟩⟩

end Parameters

variable {A X pos δ w} [Fintype U]

set_option maxHeartbeats 900000 in
theorem UprightFamily.build_above (f : A.UprightFamily X pos δ w) (minH : ℝ) :
    ∃ H, minH < H ∧ ScalarQ H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ D : A.Parameters, D.H = H ∧ D.Built X pos δ w ε := by
  obtain ⟨H₀,_,ht₀⟩ := lofty pos f.spatial
  obtain ⟨H,qH,mn,lb⟩ := rational_eventually
    ((eventually_gt_atTop minH).and (eventually_gt_atTop H₀))
  have ht := ht₀.mono fun d u b => (u b).trans lb
  have t := ht.self_of_nhds
  refine ⟨H,mn,qH,?_⟩
  filter_upwards [f.margin.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε gap p
  change 0 < ε at p
  obtain ⟨l,P,pl,sl,ql,qp,j,k,safe,c,h⟩ := f.choose p qH
  let Y (d : ℝ) := A.pick (X d) (pos d) H l P
  let C (d : ℝ) := A.walls (X d) (pos d) (Y d) H
  have good (i) : (C 0 i).Good := (k.mounted f.span pl t i).positive
  have first (i) : (C 0 i).span.1 =
      (P (A.plates.march (A.plates.mark i))).1 - (P (A.plates.mark i)).1 := by
    change (Y 0 (A.plates.march (A.plates.mark i))).1 - (Y 0 (A.plates.mark i)).1 = _
    simp only [Y,pick_first]
  have ne (i) : (C 0 i).span.1 ≠ 0 := by
    rw [first]
    refine sub_ne_zero.mpr (j.ne ?_)
    have long := A.plan.corners (A.plan.wall i).2
    have m : A.plan.base (turn (A.plan.wall i)) ≠ A.plan.base (A.plan.wall i) := by
      intro e
      exact turn_ne _ (Prod.ext (long e) rfl)
    rwa [A.plan_start,A.plan_end] at m
  obtain ⟨α,qα,r,varied⟩ := WallLine.varied p good ne (fun i => by
    rw [first]
    exact (qp _).1.sub (qp _).1)
  let D : A.Parameters := ⟨H,l,P,α⟩
  have speed : ∀ᶠ d : ℝ in 𝓝 0, ∀ i, (C d i).Regular ε (α i) := by
    refine eventually_all.mpr fun i => ?_
    have k : ContinuousAt (fun d => α i * (C d i).length) 0 := by
      change ContinuousAt (fun d => α i * Real.sqrt (sq2
        (Y d (A.plates.march (A.plates.mark i)) - Y d (A.plates.mark i)))) 0
      have cc (v) : ContinuousAt (fun d => Y d v) 0 := c v
      unfold sq2 dot2
      fun_prop
    exact (k.eventually (lt_mem_nhds (r i).1)).and (k.eventually (gt_mem_nhds (r i).2))
  refine ⟨D,rfl,f,⟨qH,ql,qp,qα⟩,pl,sl,gap,j,varied,⟨t,f.span,k,r⟩,c,?_,safe⟩
  filter_upwards [h,(ht.and speed).filter_mono nhdsWithin_le_nhds] with d a b
  exact ⟨b.1,a.2.1,a.2.2.1,b.2⟩

theorem UprightFamily.build (f : A.UprightFamily X pos δ w) :
    ∃ H, ScalarQ H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ D : A.Parameters, D.H = H ∧ D.Built X pos δ w ε := by
  obtain ⟨H,_,q,v⟩ := f.build_above 0
  exact ⟨H,q,v⟩

end VertexDecision.Cap.Pins
