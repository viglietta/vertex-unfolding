import VertexDecision.LowerFinal
import VertexDecision.WallCopy

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}

def post (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (h r d : ℝ) (j : Option A.WallIndex) (b i : Bool) :=
  (D.frame X pos d j).position (δ d) (slotPoint b i (D.rate j) h r)

def pair (A : Pins U K R) (j : Option A.WallIndex) :=
  j = none ∨ j = some A.plates.special

theorem fixed {j : Option A.WallIndex} (e : pair A j) :
    A.foundation.floor j = A.point A.root ∧
    A.foundation.floor (A.plan.succ j) = A.point A.root := by
  change A.plates.ground (A.plates.mark j) = _ ∧
    A.plates.ground (A.plates.mark (A.plates.walk j)) = _
  rw [A.plates.marked]
  have t : A.plates.along A.plates.start = A.plates.root :=
    A.plates.along.apply_symm_apply _
  rcases e with rfl | rfl <;> constructor <;> exact congrArg A.plates.point t

theorem Aligned.short (k : D.Aligned X pos ε d) (e : ε ≤ 1/16) (p : 0 < ε)
    {j : Option A.WallIndex} (s : pair A j) :
    (D.frame X pos d j).length ≤ 1 := by
  have n := k.neat.near (A.plates.mark j)
  have m := k.neat.near (A.plates.march (A.plates.mark j))
  have eq : A.plates.ground (A.plates.mark j) =
      A.plates.ground (A.plates.march (A.plates.mark j)) := by
    rw [← A.plates.marked]
    exact (fixed s).1.trans (fixed s).2.symm
  rw [← eq] at m
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
  let a := D.low X pos d (A.plates.mark j)
  let b := D.low X pos d (A.plates.march (A.plates.mark j))
  let t := X d (A.plates.ground (A.plates.mark j))
  change sq2 (a-t) < ε^2 at n
  change sq2 (b-t) < ε^2 at m
  change sq2 (b-a) ≤ 1^2
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at n m ⊢
  nlinarith [_root_.sq_nonneg (a.1+b.1-2*t.1),_root_.sq_nonneg (a.2+b.2-2*t.2)]

variable (g : D.Built X pos δ w ε)
include g

theorem Built.bit :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ j d, 4*h < |(D.frame X pos d j).span.1| := by
  refine eventually_all.mpr fun j => ?_
  have long := A.plan.corners (A.plan.wall j).2
  have m : A.plan.base (turn (A.plan.wall j)) ≠ A.plan.base (A.plan.wall j) := by
    intro e
    exact turn_ne _ (Prod.ext (long e) rfl)
  rw [A.plan_start,A.plan_end] at m
  let k := (D.target (A.plates.march (A.plates.mark j))).1 - (D.target (A.plates.mark j)).1
  have l : 0 < |k| := abs_pos.mpr (sub_ne_zero.mpr (g.distinct.ne m))
  have c : Continuous (fun h : ℝ => 4*h) := by fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds (show 4*0 < |k| by simpa using l))] with h a d
  change 4*h < |(D.low X pos d (A.plates.march (A.plates.mark j))).1 -
    (D.low X pos d (A.plates.mark j)).1|
  simpa only [low,pick_first] using a

theorem Built.wallSafe (e : ε ≤ 1/16) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j,
      WallLine.Safe (D.frame X pos d j) (δ d) (D.rate j) h r ε := by
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have small : ∀ᶠ d : ℝ in 𝓝 0, δ d < 1 :=
    g.family.varies.eventually (gt_mem_nhds (by rw [g.family.limit]; norm_num))
  filter_upwards [g.bit.filter_mono le,g.small] with h b c
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (show (0:ℝ) < 1 from one_pos) : ∀ᶠ r : ℝ in 𝓝 0, r < 1).filter_mono le] with r p q
  filter_upwards [g.keeps,g.family.valid,small.filter_mono le] with d k u v j
  exact ⟨u.positive,v.le,g.positive,e,(g.rising k).2 j,k.speeds j,c r (le_of_lt p) q.le j,b j d⟩

theorem Built.cont_post (h r : ℝ) (j : Option A.WallIndex) (b i : Bool) :
    ContinuousAt (fun d => D.post X pos δ h r d j b i) 0 := by
  let v := A.plates.mark j
  have p := fitted_cont (g.continuous v) (g.continuous (A.plates.march v))
    (g.family.chart _) (g.family.spatial _).snd.snd (g.correct g.limit v).1.positive
    (g.correct g.limit v).1.belowA (slotPoint b i (D.rate j) h r)
  exact p.fst.prodMk ((g.family.varies.mul p.snd).prodMk continuousAt_const)

omit g in
def Fits (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (w : U → ℝ) (ε h r d : ℝ) :=
  ∀ j u, A.adjacent (A.plates.mark j) u → ∀ b i c k,
    sq3 (D.post X pos δ h r d j b i - D.post X pos δ h r d j c k) < (w u - 6*ε)^2

omit g in
theorem Fits.keep [Fintype U] {f : ℝ → ℝ} {k : ℝ → ℝ} {l : ℝ → ℝ}
    (m : D.Fits X pos δ w ε (f 0) (k 0) (l 0))
    (p : ∀ j b i, ContinuousAt (fun t => D.post X pos δ (f t) (k t) (l t) j b i) 0) :
    ∀ᶠ t : ℝ in 𝓝 0, D.Fits X pos δ w ε (f t) (k t) (l t) := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun u => ?_
  by_cases a : A.adjacent (A.plates.mark j) u
  · have s : ∀ᶠ t : ℝ in 𝓝 0, ∀ b i c z,
        sq3 (D.post X pos δ (f t) (k t) (l t) j b i -
          D.post X pos δ (f t) (k t) (l t) j c z) < (w u - 6*ε)^2 := by
      refine eventually_all.mpr fun b => eventually_all.mpr fun i =>
        eventually_all.mpr fun c => eventually_all.mpr fun z => ?_
      have e := (p j b i).sub (p j c z)
      have t := ((e.fst.mul e.fst).add (e.snd.fst.mul e.snd.fst)).add (e.snd.snd.mul e.snd.snd)
      exact t.eventually (gt_mem_nhds (m j u a b i c z))
    exact s.mono fun _ e _ => e
  · exact Eventually.of_forall fun _ e => (a e).elim

omit [Fintype R] in
theorem Built.adjacent {j : Option A.WallIndex} {u : U} (a : A.adjacent (A.plates.mark j) u) :
    0 < w u - 6*ε := by
  have t := g.limit.neat.width g.positive g.slack a
  exact sub_pos.mpr ((le_add_of_nonneg_left (abs_nonneg _)).trans_lt t)

theorem Built.fits_zero [Fintype U] : D.Fits X pos δ w ε 0 0 0 := by
  intro j u a b i c k
  let C := D.frame X pos 0 j
  have m : sq3 (realize (δ 0) D.H C.p - realize (δ 0) D.H C.q) < (w u-6*ε)^2 :=
    g.metric.self_of_nhds _ _ a
  have n : sq3 (realize (δ 0) D.H C.q - realize (δ 0) D.H C.p) < (w u-6*ε)^2 := by
    rw [← neg_sub]
    simpa only [sq3,dot3,Prod.fst_neg,Prod.snd_neg,neg_mul_neg] using m
  have e : (0:ℝ) < (w u-6*ε)^2 := pow_pos (g.adjacent a) _
  change sq3 (C.position _ (slotPoint b i _ _ _) - C.position _ (slotPoint c k _ _ _)) < _
  cases b <;> cases c <;>
    simp only [initial,Frame.position,Bool.false_eq_true,ite_false,ite_true,Frame.home,Frame.away,
      sub_zero,sub_self] <;> first | exact m | exact n | simpa [sq3,dot3] using e

theorem Built.fits [Fintype U] :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
      D.Fits X pos δ w ε h r d := by
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have a : ∀ᶠ h : ℝ in 𝓝 0, D.Fits X pos δ w ε h 0 0 := by
    refine Fits.keep (f := id) (k := fun _ => 0) (l := fun _ => 0) g.fits_zero ?_
    intro j b i
    have t := smooth b i (D.rate j) 0
    unfold post Frame.position Frame.plan realize
    fun_prop
  filter_upwards [a.filter_mono le] with h m
  have v : ∀ᶠ r : ℝ in 𝓝 0, D.Fits X pos δ w ε h r 0 := by
    refine Fits.keep (f := fun _ => h) (k := id) (l := fun _ => 0) m ?_
    intro j b i
    unfold post Frame.position Frame.plan realize slotPoint bend bulge
    fun_prop
  filter_upwards [v.filter_mono le] with r n
  exact (Fits.keep (f := fun _ => h) (k := fun _ => r) (l := id) n (g.cont_post h r)).filter_mono le

end VertexDecision.Cap.Pins.Parameters
