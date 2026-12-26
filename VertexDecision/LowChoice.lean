import VertexDecision.WallLine
import VertexDecision.LowerIdeal

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Cell Filter _root_.Topology Plates

variable {U K R : Type} (A : Pins U K R)

def trimPoint (X : A.Bottom → V2) (pos : A.Bottom → V3) (H l : ℝ) (x : R) (t : ℝ) :=
  WallLine.raise (A.site X x) (A.site X (A.along x)) (pos (A.point x)).2.2
    (pos (A.point (A.along x))).2.2 l t H

def pick (X : A.Bottom → V2) (pos : A.Bottom → V3) (H l : ℝ)
    (P : Belt R → V2) (v : Belt R) :=
  if v.2 = 0 ∨ v.2 = 1 then A.trimPoint X pos H l v.1 (P v).1 else P v

def SpanX (X : A.Bottom → V2) :=
  ∀ x, (A.site X x).1 ≠ (A.site X (A.along x)).1

structure Neat (X : A.Bottom → V2) (Y : Belt R → V2) (ε : ℝ) : Prop where
  blocks : A.grid.CleanPlan Y
  around : ∀ z b, A.plates.loc z = .inr b →
    0 < Cell.turn (X b) (Y (A.plates.low z)) (Y (A.plates.low (A.plates.proceed z)))
  trim : ∀ x, WallLine.Trim (A.site X x) (A.site X (A.along x)) (Y (x,0)) (Y (x,1))
  near : ∀ v, sq2 (Y v - X (A.plates.ground v)) < ε^2

variable {A} {X : A.Bottom → V2} {pos : A.Bottom → V3} {H l ε : ℝ} {P : Belt R → V2}

theorem pick_first (v : Belt R) : (A.pick X pos H l P v).1 = (P v).1 := by
  unfold pick
  split <;> rfl

theorem pick_exact {d : ℝ} (q : A.Exact X pos d) (qh : ScalarQ H) (ql : ScalarQ l)
    (k : ∀ v, ScalarQ (P v).1 ∧ ScalarQ (P v).2) (v : Belt R) :
    ScalarQ (A.pick X pos H l P v).1 ∧ ScalarQ (A.pick X pos H l P v).2 := by
  unfold pick
  split
  · exact WallLine.exact (q.2 _).2 (q.2 _).2 (q.2 _).1.2.2 (q.2 _).1.2.2 ql (k v).1 qh
  · exact k v

theorem pick_tends {I : Type} {L : Filter I} {X' : I → A.Bottom → V2}
    {p : I → A.Bottom → V3} {l' : I → ℝ} {P' : I → Belt R → V2}
    (s : A.SpanX X)
    (x : ∀ b, Tendsto (fun i => X' i b) L (𝓝 (X b)))
    (a : ∀ b, Tendsto (fun i => p i b) L (𝓝 (pos b)))
    (t : Tendsto l' L (𝓝 l)) (r : ∀ v, Tendsto (fun i => P' i v) L (𝓝 (P v)))
    (v : Belt R) :
    Tendsto (fun i => A.pick (X' i) (p i) H (l' i) (P' i) v) L (𝓝 (A.pick X pos H l P v)) := by
  by_cases e : v.2 = 0 ∨ v.2 = 1
  · simp only [pick,ite_eq_left e]
    exact WallLine.tends (s v.1) (x _) (x _) (a _).snd_nhds.snd_nhds (a _).snd_nhds.snd_nhds
      t (r _).fst_nhds tendsto_const_nhds
  · simp only [pick,ite_eq_right e]
    exact r v

variable [Fintype R]

theorem Drawing.pick_id (G : A.Drawing X) (s : A.SpanX X) (pos : A.Bottom → V3) (H : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, A.pick X pos H 0 (A.lowAt X t) = A.lowAt X t := by
  filter_upwards [G.approaches] with t k
  funext v
  rcases v with ⟨x,i⟩
  rcases phases i with rfl|rfl|rfl|rfl
  · exact WallLine.anchored (s x) (k x).1 _ _ _
  · exact WallLine.anchored (s x) (k x).2 _ _ _
  · rfl
  · rfl

theorem Drawing.neat [Fintype U] (G : A.Drawing X) (s : A.SpanX X) (p : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, A.Neat X (A.lowAt X t) ε := by
  have trim : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x, WallLine.Trim (A.site X x)
      (A.site X (A.along x)) (A.lowAt X t (x,0)) (A.lowAt X t (x,1)) := by
    refine eventually_all.mpr fun x => ?_
    simpa only [A.low_zero,A.low_one] using WallLine.trim_inset (s x)
  filter_upwards [G.clean,trim,self_mem_nhdsWithin,(gt_mem_nhds p).filter_mono
    nhdsWithin_le_nhds] with t b r pt lt
  change 0 < t at pt
  change t < ε at lt
  refine ⟨b,?_,r,?_⟩
  · intro z c hz
    have ht := (A.plates.loc_same z).trans hz
    unfold lowAt
    rw [A.low_center z _ hz,A.low_center _ _ ht]
    have j (a b : V2) :
        Cell.turn (X c) (X c+t • a) (X c+t • b) = t^2 * det a b := by
      simp [Cell.turn,det]; ring
    rw [j]
    exact mul_pos (sq_pos_of_pos pt) (G.radial _ _ hz)
  · intro v
    have j : sq2 (A.lowAt X t v - X (A.plates.ground v)) = t^2 * sq2 (A.ray X v) := by
      simp [lowAt,sq2,dot2]; ring
    rw [j,G.on_circle,mul_one]
    exact pow_lt_pow_left₀ lt pt.le (by decide)

theorem Neat.keep [Fintype U] {I : Type} {L : Filter I} {X' : I → A.Bottom → V2}
    {Y : Belt R → V2} {P' : I → Belt R → V2}
    (h : A.Neat X Y ε) (s : A.SpanX X)
    (x : ∀ b, Tendsto (fun i => X' i b) L (𝓝 (X b)))
    (r : ∀ v, Tendsto (fun i => P' i v) L (𝓝 (Y v))) :
    ∀ᶠ i in L, A.Neat (X' i) (P' i) ε := by
  classical
  let : Fintype A.Bottom := Fintype.ofSurjective _ A.point_onto
  have b := h.blocks.keep r
  have a : ∀ᶠ i in L, ∀ z c, A.plates.loc z = .inr c →
      0 < Cell.turn (X' i c) (P' i (A.plates.low z)) (P' i (A.plates.low (A.plates.proceed z))) := by
    refine eventually_all.mpr fun z => eventually_all.mpr fun c => ?_
    by_cases e : A.plates.loc z = .inr c
    · have m := (r (A.plates.low z)).sub (x c)
      have n := (r (A.plates.low (A.plates.proceed z))).sub (x c)
      have k := (m.fst_nhds.mul n.snd_nhds).sub (m.snd_nhds.mul n.fst_nhds)
      exact (k.eventually (lt_mem_nhds (h.around z c e))).mono (fun _ q _ => q)
    exact Eventually.of_forall fun _ g => (e g).elim
  have t := eventually_all.mpr fun z =>
    (h.trim z).keep (s z) (x _) (x _) (r _) (r _)
  have g : ∀ᶠ i in L, ∀ v, sq2 (P' i v - X' i (A.plates.ground v)) < ε^2 := by
    refine eventually_all.mpr fun v => ?_
    have m := (r v).sub (x (A.plates.ground v))
    have k := (m.fst_nhds.mul m.fst_nhds).add (m.snd_nhds.mul m.snd_nhds)
    exact k.eventually (gt_mem_nhds (h.near v))
  filter_upwards [b,a,t,g] with i blk ang cut near
  exact ⟨blk,ang,cut,near⟩

end VertexDecision.Cap.Pins

namespace VertexDecision.Cap.Pins
open Flare Plane Cell Filter _root_.Topology Plates

variable {U K R : Type} {A : Pins U K R} {X : A.Bottom → V2} {pos : A.Bottom → V3}
variable {H l ε : ℝ} {P : Belt R → V2} [Fintype R] [Fintype U]

theorem Drawing.rational_neat (G : A.Drawing X) (s : A.SpanX X)
    (p : 0 < ε) (pos : A.Bottom → V3) (H : ℝ) :
    ∃ l : ℝ, ∃ P : Belt R → V2, 0 < l ∧ l < ε ∧ ScalarQ l ∧
      (∀ v, ScalarQ (P v).1 ∧ ScalarQ (P v).2) ∧ Function.Injective (fun v => (P v).1) ∧
      A.Neat X (A.pick X pos H l P) ε ∧ A.Safe (A.packed X (A.pick X pos H l P)) := by
  obtain ⟨t,y,k,idn⟩ := (G.safe.and ((G.neat s p).and (G.pick_id s pos H))).exists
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
  obtain ⟨d,pd,qd,bd,kd,jd,sd⟩ := positive_rat
    (b.and (a.and (j.and ((gt_mem_nhds p).filter_mono nhdsWithin_le_nhds))))
  exact ⟨d,f d,pd,sd,qd,q _ pd,jd,kd,bd⟩

variable {X' : ℝ → A.Bottom → V2} {pos' : ℝ → A.Bottom → V3} {δ : ℝ → ℝ} {w : U → ℝ}

theorem UprightFamily.choose (g : A.UprightFamily X' pos' δ w) (p : 0 < ε)
    (qH : ScalarQ H) :
    ∃ l : ℝ, ∃ P : Belt R → V2, 0 < l ∧ l < ε ∧ ScalarQ l ∧
      (∀ v, ScalarQ (P v).1 ∧ ScalarQ (P v).2) ∧ Function.Injective (fun v => (P v).1) ∧
      A.Neat (X' 0) (A.pick (X' 0) (pos' 0) H l P) ε ∧
      A.Safe (A.packed (X' 0) (A.pick (X' 0) (pos' 0) H l P)) ∧
      (∀ v, ContinuousAt (fun d => A.pick (X' d) (pos' d) H l P v) 0) ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, A.Upright (X' d) (pos' d) (δ d) w ∧ A.SpanX (X' d) ∧
        A.Neat (X' d) (A.pick (X' d) (pos' d) H l P) ε ∧
        (ScalarQ d → A.Exact (X' d) (pos' d) (δ d) ∧
          ∀ v, ScalarQ (A.pick (X' d) (pos' d) H l P v).1 ∧
            ScalarQ (A.pick (X' d) (pos' d) H l P v).2) := by
  obtain ⟨l,P,h,m,ql,qp,j,k,y⟩ := g.drawing.rational_neat g.span p (pos' 0) H
  have cv : ∀ v, ContinuousAt (fun d => A.pick (X' d) (pos' d) H l P v) 0 :=
    pick_tends g.span g.chart g.spatial tendsto_const_nhds (fun _ => tendsto_const_nhds)
  have s : ∀ᶠ d : ℝ in 𝓝 0, A.SpanX (X' d) := by
    refine eventually_all.mpr fun x => ?_
    have c := ((g.chart (A.point x)).fst.sub (g.chart (A.point (A.along x))).fst)
    exact (c.eventually_ne (y := 0) (sub_ne_zero.mpr (g.span x))).mono
      (fun _ e => sub_ne_zero.mp e)
  have keep : ∀ᶠ d : ℝ in 𝓝 0, A.Neat (X' d) (A.pick (X' d) (pos' d) H l P) ε :=
    k.keep g.span g.chart cv
  refine ⟨l,P,h,m,ql,qp,j,k,y,cv,?_⟩
  filter_upwards [g.valid,g.exact,(s.and keep).filter_mono nhdsWithin_le_nhds] with d a b e
  exact ⟨a,e.1,e.2,fun f => ⟨b f,pick_exact (b f) qH ql qp⟩⟩

end VertexDecision.Cap.Pins
