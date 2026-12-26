import VertexDecision.CoreEdges
import VertexDecision.RimRegular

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

def baseline (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (S : A.Design sel) (h ν : ℝ) (i) :=
  (D.platform X pos (fun _ => 1) S h ν 0 0 i).1

theorem baseline_eq {S T : A.Design sel} (e : S.center = T.center) :
    D.baseline X pos S h ν = D.baseline X pos T h ν := by
  funext i
  have z : D.dips X pos S h ν 0 0 = D.dips X pos T h ν 0 0 := by
    funext a
    simp only [dips,centers,e]
  simp only [baseline,platform,centers,e,z]

theorem DistinctOld.first_pair (g : D.DistinctOld S h ν X pos)
    (i : Raw A.Tile A.WallIndex) :
    let t := A.plan.roof A.plates.special i
    D.baseline X pos S h ν (.inr t.a) ≠ D.baseline X pos S h ν (.inr t.b) := by
  let u := D.baseline X pos S h ν
  have hubs (s t : Side A.Tile) (e : s ≠ t) :
      u (.inr (hub s)) ≠ u (.inr (hub t)) := g.hubs.ne e
  have slots (s : Side A.Tile) (b : Bool) (p : A.WallIndex) (k : Fin 3) :
      u (.inr (hub s)) ≠ u (.inr (slot b p k)) := by
    cases b
    · exact g.gap s false p k
    exact g.gap s true p k
  have same (b : Bool) (p : A.WallIndex) (i j : Fin 3) (e : i ≠ j) :
      u (.inr (slot b p i)) ≠ u (.inr (slot b p j)) := by
    cases b
    · exact (g.slots false p).ne e
    exact (g.slots true p).ne e
  rcases i with s|s|⟨k,b,p⟩
  · exact hubs (prev s) s (fun e => turn_ne s ((congrArg Cap.turn e).symm.trans (turn_prev s)))
  · by_cases m : A.plan.mate s = s
    · obtain ⟨v,rfl⟩ := (A.plan.fixed _).mp m
      rw [A.plan.roof_wall]
      exact slots _ _ _ _
    rw [A.plan.roof_flip _ m]
    exact hubs _ _ (Ne.symm m)
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) k with rfl|rfl|rfl
  · rw [roof,notch,entryFan]
    dsimp only
    split
    · exact g.posts.ne (a₁ := (false,p,true)) (a₂ := (true,p,false)) (by simp)
    exact slots _ _ _ _
  · exact same b p 0 1 (by decide)
  exact same b p 1 2 (by decide)

def maximumSpan (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (S : A.Design sel) (h ν : ℝ) (i : Raw A.Tile A.WallIndex) :=
  let t := A.plan.roof A.plates.special i
  let u := D.baseline X pos S h ν
  max |u (.inr t.a)-u t.c| |u (.inr t.b)-u t.c|

theorem Prepared.span_pos (g : D.Prepared X pos S) (i : Raw A.Tile A.WallIndex) :
    0 < D.maximumSpan X pos S 0 0 i := by
  have eq (a) : D.baseline X pos S 0 0 a = (D.collapsed X pos S.center a).1 :=
    congrArg Prod.fst (D.collapsed_plan X pos S a)
  simp only [maximumSpan,eq,lt_max_iff]
  rcases g.centers.spread i false with e|e
  · exact .inl (abs_pos.mpr (sub_ne_zero.mpr e))
  exact .inr (abs_pos.mpr (sub_ne_zero.mpr e))

theorem span_limit {I : Type} {F : Filter I} {h' ν' : I → ℝ}
    (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (S : A.Design sel) (t : Tendsto h' F (𝓝 h)) (u : Tendsto ν' F (𝓝 ν))
    (i : Raw A.Tile A.WallIndex) :
    Tendsto (fun k => D.maximumSpan X pos S (h' k) (ν' k) i)
      F (𝓝 (D.maximumSpan X pos S h ν i)) := by
  have z (j) : Tendsto (fun k => D.baseline X pos S (h' k) (ν' k) j)
      F (𝓝 (D.baseline X pos S h ν j)) :=
    ((variation_fixed D X pos (fun _ => 1) 0 t u (tendsto_const_nhds (x := 0))
      (tendsto_const_nhds (x := 0))).position S j).fst_nhds
  exact ((z _).sub (z _)).abs.max ((z _).sub (z _)).abs

theorem Prepared.span_wide (g : D.Prepared X pos S) {η : ℝ} (p : 0 < η) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ i,
      h < η * D.maximumSpan X pos S h ν i := by
  have k : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, h < η * D.maximumSpan X pos S h 0 i :=
    eventually_all.mpr fun i => from_right.eventually_lt
      ((span_limit D X pos S from_right tendsto_const_nhds i).const_mul η)
      (mul_pos p (g.span_pos i))
  filter_upwards [k] with h q
  exact eventually_all.mpr fun i => tendsto_const_nhds.eventually_lt
    ((span_limit D X pos S tendsto_const_nhds from_right i).const_mul η) (q i)


end VertexDecision.Cap.Pins.Parameters
