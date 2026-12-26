import VertexDecision.BlueprintLimit

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {δ : ℝ → ℝ}
variable {h r d ν depth : ℝ} {j : A.Tile} {sel : Nonroot j → Fin 3} (S : A.Design sel)

variable {I : Type} {F : Filter I} {h' r' d' ν' depth' : I → ℝ}

structure Variation (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (F : Filter I) (h' ν' depth' d' r' : I → ℝ) (h ν depth d r : ℝ) : Prop where
  low : ∀ a, Tendsto (fun i => D.low X pos (d' i) a) F (𝓝 (D.low X pos d a))
  mouth : ∀ a b c, Tendsto (fun i => D.lifted X pos (h' i) (r' i) (d' i) a b c) F
    (𝓝 (D.lifted X pos h r d a b c))
  compression : Tendsto (fun i => δ (d' i)) F (𝓝 (δ d))
  height : Tendsto h' F (𝓝 h)
  opening : Tendsto ν' F (𝓝 ν)
  cut : Tendsto depth' F (𝓝 depth)
  curve : Tendsto r' F (𝓝 r)

namespace Variation
variable (G : D.Variation X pos δ F h' ν' depth' d' r' h ν depth d r)
include G

theorem hub (s : Side A.Tile) :
    Tendsto (fun i => D.centers X pos S (ν' i) (d' i) s) F (𝓝 (D.centers X pos S ν d s)) :=
  tendsto_const_nhds.add
    (G.opening.smul (tendsto_const_nhds.sub (G.low (A.plan.base (prev s)))))

theorem dip (a : Bool × A.WallIndex) :
    Tendsto (fun i => D.dips X pos S (h' i) (ν' i) (d' i) (r' i) a) F
      (𝓝 (D.dips X pos S h ν d r a)) :=
  ((G.opening.const_sub 1).smul (tendsto_const_nhds.smul
    ((G.mouth a.1 a.2 false).add (G.mouth a.1 a.2 true)))).add (G.opening.smul (G.hub S _))

omit [Fintype R] in
theorem line :
    Tendsto (fun i => D.upperLine (h' i) (r' i)) F (𝓝 (D.upperLine h r)) :=
  tendsto_const_nhds.add (G.height.mul (tendsto_const_nhds.add G.curve))

omit [Fintype R] in
theorem elevation (a : High A.Tile A.WallIndex) :
    Tendsto (fun i => D.ceiling (h' i) (r' i) a) F (𝓝 (D.ceiling h r a)) := by
  have edge (b p k) : Tendsto (fun i => D.edgeZ (h' i) (r' i) b p k) F (𝓝 (D.edgeZ h r b p k)) := by
    let f (t : ℝ × ℝ) := D.edgeZ t.1 t.2 b p k
    have c : Continuous f := by
      cases b <;> cases k <;> simp only [f,edgeZ,slotPoint,tick,bend,bulge,ite_true,ite_false,
        Bool.false_eq_true] <;> fun_prop
    change Tendsto (f ∘ (fun i => (h' i,r' i))) F (𝓝 (f (h,r)))
    exact (c.continuousAt (x := (h,r))).tendsto.comp (G.height.prodMk_nhds G.curve)
  have z (b p k) : Tendsto (fun i => D.markZ (h' i) (r' i) b p k) F (𝓝 (D.markZ h r b p k)) := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) k with rfl|rfl|rfl
    · exact edge b p false
    · exact G.line
    exact edge b p true
  rcases a with ⟨k,(t|p)|p⟩
  · exact G.line
  · exact z false p k
  exact z true p k

theorem position (a) :
    Tendsto (fun i => D.platform X pos δ S (h' i) (ν' i) (d' i) (r' i) a) F
      (𝓝 (D.platform X pos δ S h ν d r a)) := by
  have slot (b p k) :
      Tendsto (fun i => slotPlan (D.lifted X pos (h' i) (r' i) (d' i))
        (D.dips X pos S (h' i) (ν' i) (d' i) (r' i)) b p k) F
        (𝓝 (slotPlan (D.lifted X pos h r d) (D.dips X pos S h ν d r) b p k)) := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) k with rfl|rfl|rfl
    · exact G.mouth b p false
    · exact G.dip S (b,p)
    exact G.mouth b p true
  have plan :
      Tendsto (fun i => placeAt (D.low X pos (d' i)) (D.centers X pos S (ν' i) (d' i))
        (D.lifted X pos (h' i) (r' i) (d' i)) (D.dips X pos S (h' i) (ν' i) (d' i) (r' i)) a) F
        (𝓝 (placeAt (D.low X pos d) (D.centers X pos S ν d) (D.lifted X pos h r d)
          (D.dips X pos S h ν d r) a)) := by
    rcases a with b|⟨k,(t|p)|p⟩
    · exact G.low b
    · exact G.hub S (k,t)
    · exact slot false p k
    exact slot true p k
  refine plan.fst_nhds.prodMk_nhds ((G.compression.mul plan.snd_nhds).prodMk_nhds ?_)
  rcases a with a|a
  · exact tendsto_const_nhds
  exact G.elevation a

set_option maxHeartbeats 700000 in
theorem design (τ : A.Lift sel) (c : Ordinary A.WallIndex sel) :
    Converges F (fun i => D.facePlan X pos δ S (h' i) (ν' i) (d' i) (r' i) τ c)
      (D.facePlan X pos δ S h ν d r τ c) := by
  let q := A.plan.arranged A.plates.special sel S.order c
  have a := G.position S (.inr q.a)
  have b := G.position S (.inr q.b)
  have m := G.position S q.c
  have l := G.line.add ((G.curve.mul_const ((τ c).val+1:ℝ)).div_const ((A.sizeGrid sel:ℝ)+1))
  have f := (S.patch c).apex_limit a b m l
  refine ⟨?_,?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · exact a
  · exact b
  · exact m
  exact f

theorem rim (τ : A.Lift sel) (e : A.Bank sel) (a : Fin 3) :
    Tendsto (fun i => D.realPoint X pos δ S (h' i) (ν' i) (depth' i) (d' i) (r' i) τ e a) F
      (𝓝 (D.realPoint X pos δ S h ν depth d r τ e a)) := by
  rcases e with e|⟨m,c⟩
  · exact G.position S (.inr (a,e))
  exact (G.design S τ c).tip G.curve G.cut _ (.inr (m,a))

end Variation
end VertexDecision.Cap.Pins.Parameters
