import VertexDecision.LowBend
import VertexDecision.WallBatch

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Cell Filter _root_.Topology Plates

variable {U K R : Type} {A : Pins U K R} {X : A.Bottom → V2} {pos : A.Bottom → V3}
variable {H l ε : ℝ} {P : Belt R → V2} [Fintype R] [Fintype U]

theorem Drawing.rational_folded (G : A.Drawing X) (s : A.SpanX X)
    (p : 0 < ε) (pos : A.Bottom → V3) (H : ℝ)
    (tall : ∀ b, (pos b).2.2 < H) :
    ∃ l : ℝ, ∃ P : Belt R → V2, 0 < l ∧ l < ε ∧ ScalarQ l ∧
      (∀ v, ScalarQ (P v).1 ∧ ScalarQ (P v).2) ∧ Function.Injective (fun v => (P v).1) ∧
      A.Neat X (A.pick X pos H l P) ε ∧ A.Safe (A.packed X (A.pick X pos H l P)) ∧
      A.Folded X pos H (A.pick X pos H l P) := by
  obtain ⟨t,y,k,idn,ang⟩ := (G.safe.and ((G.neat s p).and ((G.pick_id s pos H).and G.approaches))).exists
  obtain ⟨f,r,q,j⟩ := rational_approx (A.lowAt X t)
  have ct : ∀ v, Tendsto (fun d => A.pick X pos H d (f d) v) (𝓝[>] 0) (𝓝 (A.lowAt X t v)) := by
    have c : ∀ v, Tendsto (fun d => A.pick X pos H d (f d) v) (𝓝[>] 0)
        (𝓝 (A.pick X pos H 0 (A.lowAt X t) v)) :=
      pick_tends s (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
        nhdsWithin_le_nhds r
    rwa [idn] at c
  have a : ∀ᶠ d : ℝ in 𝓝[>] 0, A.Neat X (A.pick X pos H d (f d)) ε :=
    k.keep s (fun _ => tendsto_const_nhds) ct
  have b : ∀ᶠ d : ℝ in 𝓝[>] 0, A.Safe (A.packed X (A.pick X pos H d (f d))) := by
    apply y.keep
    rintro (x|v|⟨v,u,i⟩)
    · exact tendsto_const_nhds
    · exact ct v
    · exact ct (if u then A.plates.march v else v)
  have bend : ∀ᶠ d : ℝ in 𝓝[>] 0, A.Folded X pos H (A.pick X pos H d (f d)) :=
    (k.folded G s ang tall).keep (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) ct
  obtain ⟨d,pd,qd,e,bd,kd,jd,sd⟩ := positive_rat
    (bend.and (b.and (a.and (j.and ((gt_mem_nhds p).filter_mono nhdsWithin_le_nhds)))))
  exact ⟨d,f d,pd,sd,qd,q _ pd,jd,kd,bd,e⟩

variable {X' : ℝ → A.Bottom → V2} {pos' : ℝ → A.Bottom → V3} {δ : ℝ → ℝ} {w : U → ℝ}

theorem UprightFamily.choose_folded (g : A.UprightFamily X' pos' δ w) (p : 0 < ε)
    (qH : ScalarQ H) (tall : ∀ b, (pos' 0 b).2.2 < H) :
    ∃ l : ℝ, ∃ P : Belt R → V2, 0 < l ∧ l < ε ∧ ScalarQ l ∧
      (∀ v, ScalarQ (P v).1 ∧ ScalarQ (P v).2) ∧ Function.Injective (fun v => (P v).1) ∧
      A.Neat (X' 0) (A.pick (X' 0) (pos' 0) H l P) ε ∧
      A.Safe (A.packed (X' 0) (A.pick (X' 0) (pos' 0) H l P)) ∧
      A.Folded (X' 0) (pos' 0) H (A.pick (X' 0) (pos' 0) H l P) ∧
      (∀ v, ContinuousAt (fun d => A.pick (X' d) (pos' d) H l P v) 0) ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, A.Upright (X' d) (pos' d) (δ d) w ∧ A.SpanX (X' d) ∧
        A.Neat (X' d) (A.pick (X' d) (pos' d) H l P) ε ∧
        (ScalarQ d → A.Exact (X' d) (pos' d) (δ d) ∧
          ∀ v, ScalarQ (A.pick (X' d) (pos' d) H l P v).1 ∧
            ScalarQ (A.pick (X' d) (pos' d) H l P v).2) := by
  obtain ⟨l,P,h,m,ql,qp,j,k,y,t⟩ := g.drawing.rational_folded g.span p (pos' 0) H tall
  have cv : ∀ v, ContinuousAt (fun d => A.pick (X' d) (pos' d) H l P v) 0 :=
    pick_tends g.span g.chart g.spatial tendsto_const_nhds (fun _ => tendsto_const_nhds)
  have s : ∀ᶠ d : ℝ in 𝓝 0, A.SpanX (X' d) := by
    refine eventually_all.mpr fun x => ?_
    have c := ((g.chart (A.point x)).fst.sub (g.chart (A.point (A.along x))).fst)
    exact (c.eventually_ne (y := 0) (sub_ne_zero.mpr (g.span x))).mono
      (fun _ e => sub_ne_zero.mp e)
  have keep : ∀ᶠ d : ℝ in 𝓝 0, A.Neat (X' d) (A.pick (X' d) (pos' d) H l P) ε :=
    k.keep g.span g.chart cv
  refine ⟨l,P,h,m,ql,qp,j,k,y,t,cv,?_⟩
  filter_upwards [g.valid,g.exact,(s.and keep).filter_mono nhdsWithin_le_nhds] with d a b e
  exact ⟨a,e.1,e.2,fun f => ⟨b f,pick_exact (b f) qH ql qp⟩⟩

end VertexDecision.Cap.Pins

namespace VertexDecision.Cap.Pins
open Flare Plane Cell Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U]
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ}

set_option maxHeartbeats 900000 in
theorem UprightFamily.build_folded (f : A.UprightFamily X pos δ w) (minH : ℝ) :
    ∃ H, minH < H ∧ ScalarQ H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ D : A.Parameters, D.H = H ∧ D.Built X pos δ w ε ∧ A.Folded (X 0) (pos 0) H (D.low X pos 0) := by
  obtain ⟨H₀,_,ht₀⟩ := lofty pos f.spatial
  obtain ⟨H,qH,mn,lb⟩ := rational_eventually
    ((eventually_gt_atTop minH).and (eventually_gt_atTop H₀))
  have ht := ht₀.mono fun d u b => (u b).trans lb
  have t := ht.self_of_nhds
  refine ⟨H,mn,qH,?_⟩
  filter_upwards [f.margin.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε gap p
  change 0 < ε at p
  obtain ⟨l,P,pl,sl,ql,qp,j,k,safe,bend,c,h⟩ := f.choose_folded p qH (fun b => by linarith [t b])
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
  refine ⟨D,rfl,⟨f,⟨qH,ql,qp,qα⟩,pl,sl,gap,j,varied,⟨t,f.span,k,r⟩,c,?_,safe⟩,bend⟩
  filter_upwards [h,(ht.and speed).filter_mono nhdsWithin_le_nhds] with d a b
  exact ⟨b.1,a.2.1,a.2.2.1,b.2⟩


omit [Fintype U] in
theorem Parameters.Built.folds {ε : ℝ} {D : A.Parameters} (g : D.Built X pos δ w ε)
    (f : A.Folded (X 0) (pos 0) D.H (D.low X pos 0)) :
    ∀ᶠ d : ℝ in 𝓝 0, A.Folded (X d) (pos d) D.H (D.low X pos d) :=
  f.keep g.family.chart g.family.spatial g.continuous

end VertexDecision.Cap.Pins
