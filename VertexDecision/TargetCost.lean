import VertexDecision.DyadicProgram

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Jet Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] {n : ℕ}
variable {X : A.Bottom → V2} {pos : A.Bottom → V3} {H ε : ℝ}

theorem Drawing.grid (g : A.Drawing X) (s : A.SpanX X) (p : 0 < ε)
    (h : ∀ b, (pos b).2.2 < H) (x : ∀ b, SmallRat2 n (X b))
    (z : ∀ b, SmallRat3 n (pos b)) (q : SmallRat n H) (r : SmallRat n ε)
    {P : Belt R → V2} (small : ∀ v, SmallRat2 (targetCost n (Fintype.card R)) (P v))
    (inj : Function.Injective (fun v => (P v).1))
    (near : ∀ v, Jet.Near (2^(bits n):ℝ)⁻¹ (A.lowAt X (2^(bits n):ℝ)⁻¹ v) (P v)) :
    let l := ((2^(bits n):ℝ)⁻¹)^3
    0 < l ∧ l < ε ∧ SmallRat (targetCost n (Fintype.card R)) l ∧
      (∀ v, SmallRat2 (targetCost n (Fintype.card R)) (P v)) ∧ Function.Injective (fun v => (P v).1) ∧
      A.Neat X (A.pick X pos H l P) ε ∧ A.Safe (A.packed X (A.pick X pos H l P)) ∧
      A.Folded X pos H (A.pick X pos H l P) := by
  have low : 2*n+1+1 ≤ bits n := fee_low _ _ _
  let t := (2^(bits n):ℝ)⁻¹
  have w : Fine (2*n+1) tipIndex (defect (2*n+1)) t := finite_step _ _ _
  have p' := w.probe.pos
  have x' (b) : SmallRat2 (2*n+1) (X b) := (x b).mono (by omega)
  have z' (b) : SmallRat3 (2*n+1) (pos b) := (z b).mono (by omega)
  have ray := target_ray x' g p' w.probe.small z' (q.mono (by omega)) s near
  refine ⟨by positivity,thin ε p r _ (by omega),?_,small,inj,?_⟩
  · exact ((SmallRat.power (bits n)).inv.pow 3).mono (by unfold targetCost;omega)
  exact w.low tip_pos g s p h x' (fun b => (q.sub (z b).2.2).mono (by omega))
    (fun i => ((x (A.point (A.along i))).1.sub (x (A.point i)).1).mono (by omega))
    ((r.pow 2).mono (by omega)) ray

theorem Drawing.targets (g : A.Drawing X) (s : A.SpanX X) (p : 0 < ε)
    (h : ∀ b, (pos b).2.2 < H) (x : ∀ b, SmallRat2 n (X b))
    (z : ∀ b, SmallRat3 n (pos b)) (q : SmallRat n H) (r : SmallRat n ε) :
    ∃ l : ℝ, ∃ P : Belt R → V2, 0 < l ∧ l < ε ∧ SmallRat (targetCost n (Fintype.card R)) l ∧
      (∀ v, SmallRat2 (targetCost n (Fintype.card R)) (P v)) ∧ Function.Injective (fun v => (P v).1) ∧
      A.Neat X (A.pick X pos H l P) ε ∧ A.Safe (A.packed X (A.pick X pos H l P)) ∧
      A.Folded X pos H (A.pick X pos H l P) := by
  obtain ⟨P,small,inj,near⟩ := Jet.targets (A:=A) (X:=X) (n:=n) (fun b => (x b).mono (by omega)) g
  exact ⟨_,P,g.grid s p h x z q r small inj near⟩

def constructionBits (n m : ℕ) := 1000*(targetCost n m+n+m+1)

theorem target_low (n m : ℕ) : n ≤ targetCost n m := by
  have a : 2*n+1+1 ≤ bits n := fee_low _ _ _
  unfold targetCost
  omega

theorem construction_linear (n m : ℕ) :
    constructionBits n m ≤ constructionBits 0 0 * (n+m+1) := by
  have grow (b x : ℕ) (hx : x ≤ b * (n + 1)) (hb : 1 ≤ b) :
      1000 * (2 * (3 * x) + 4*m + 3 + n + m + 1) ≤
        1000 * (2 * (3 * b) + 4*0 + 3 + 0 + 0 + 1) * (n + m + 1) := by
    have hm := Nat.mul_le_mul_right m hb
    have eq : b * (n + m + 1) = b * (n + 1) + b * m := by
      rw [show n + m + 1 = n + 1 + m by omega, Nat.mul_add]
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_zero, Nat.add_zero, Nat.one_mul]
    omega
  exact grow (bits 0) (bits n) (bits_linear n)
    (le_trans (by decide : 1 ≤ 2*0+1+1) (fee_low _ _ _))

variable {X' : ℝ → A.Bottom → V2} {pos' : ℝ → A.Bottom → V3} {δ : ℝ → ℝ} {w : U → ℝ}

theorem UprightFamily.build_grid (f : A.UprightFamily X' pos' δ w)
    {g : Dyadic.Layout R (4*Fintype.card R)} (v : g.Valid A (X' 0) (pos' 0))
    {H ε : ℚ} (p : 0 < (ε:ℝ))
    (h : ∀ b, (pos' 0 b).2.2 + 1 < H) (gap : A.slack (X' 0) w ε)
    (x : ∀ b, SmallRat2 n (X' 0 b)) (z : ∀ b, SmallRat3 n (pos' 0 b))
    (q : SmallRat n H) (r : SmallRat n ε) :
    let D := g.program A n H ε
    D.H = H ∧ D.Built X' pos' δ w ε ∧
      A.Folded (X' 0) (pos' 0) H (D.low X' pos' 0) ∧
      D.Cost (constructionBits n (Fintype.card R)) := by
  let t := targetCost n (Fintype.card R)
  have nt : n ≤ t := target_low n _
  let l := ((2^(bits n):ℝ)⁻¹)^3
  let P := fun u => Dyadic.realPair (g.label n u)
  obtain ⟨small,inj,near⟩ := v.targets (n:=n) (fun b => (x b).mono (by omega)) f.drawing
  obtain ⟨pl,sl,ql,qp,j,k,safe,bend⟩ := f.drawing.grid f.span p
    (fun b => by linarith only [h b]) x z q r small inj near
  let Y (d : ℝ) := A.pick (X' d) (pos' d) H l P
  let C (d : ℝ) := A.walls (X' d) (pos' d) (Y d) H
  have good (i) : (C 0 i).Good := (k.mounted f.span pl h i).positive
  have ne (i) : (C 0 i).span.1 ≠ 0 := by
    change (Y 0 (A.plates.march (A.plates.mark i))).1 - (Y 0 (A.plates.mark i)).1 ≠ 0
    simp only [Y,pick_first]
    refine sub_ne_zero.mpr (j.ne ?_)
    have long := A.plan.corners (A.plan.wall i).2
    have m : A.plan.base (turn (A.plan.wall i)) ≠ A.plan.base (A.plan.wall i) := by
      intro e
      exact turn_ne _ (Prod.ext (long e) rfl)
    rwa [A.plan_start,A.plan_end] at m
  have bound (v) : SmallRat2 (20*(t+1)) (Y 0 v) := by
    let D : A.Parameters := ⟨H,l,P,fun _ => 0⟩
    have limit : D.Cost t := ⟨q.mono nt,ql,qp,fun _ => SmallRat.zero _⟩
    exact limit.low (X := X') (pos := pos') (d := 0)
      (fun b => (x b).mono nt) (fun b => (z b).mono nt) v
  have span (i) : SmallRat2 (41*(t+1)) (C 0 i).span :=
    ((bound (A.plates.march (A.plates.mark i))).sub (bound (A.plates.mark i))).mono (by omega)
  let α w := (g.speeds n (Fintype.card R) H ε (A.plates.mark w):ℝ)
  obtain ⟨qα,a,varied⟩ := v.varied (n:=n) H ε p (r.mono (by unfold Dyadic.weight;unfold t at nt;omega))
    good ne span
  let D : A.Parameters := ⟨H,l,P,α⟩
  have bd : D.Cost (constructionBits n (Fintype.card R)) := by
    refine ⟨q.mono ?_,ql.mono ?_,fun v => (qp v).mono ?_,fun i => (qα i).mono ?_⟩ <;>
      unfold constructionBits <;> first | omega | unfold Dyadic.weight;unfold t at nt;omega
  have c : ∀ v, ContinuousAt (fun d => Y d v) 0 :=
    pick_tends f.span f.chart f.spatial tendsto_const_nhds (fun _ => tendsto_const_nhds)
  have speed : ∀ᶠ d : ℝ in 𝓝 0, ∀ i, (C d i).Regular ε (α i) := by
    refine eventually_all.mpr fun i => ?_
    have m : ContinuousAt (fun d => α i * (C d i).length) 0 := by
      change ContinuousAt (fun d => α i * Real.sqrt (sq2
        (Y d (A.plates.march (A.plates.mark i)) - Y d (A.plates.mark i)))) 0
      unfold sq2 dot2
      fun_prop
    exact (m.eventually (lt_mem_nhds (a i).1)).and (m.eventually (gt_mem_nhds (a i).2))
  have openX : ∀ᶠ d : ℝ in 𝓝 0, A.SpanX (X' d) := by
    refine eventually_all.mpr fun b => ?_
    have t := (f.chart (A.point b)).fst.sub (f.chart (A.point (A.along b))).fst
    exact (t.eventually_ne (y := 0) (sub_ne_zero.mpr (f.span b))).mono (fun _ e => sub_ne_zero.mp e)
  let : Fintype A.Bottom := Fintype.ofSurjective _ A.point_onto
  have ht : ∀ᶠ d : ℝ in 𝓝 0, ∀ b, (pos' d b).2.2 + 1 < H :=
    eventually_all.mpr fun b => ((f.spatial b).snd.snd.add continuousAt_const).eventually
      (gt_mem_nhds (h b))
  refine ⟨rfl,⟨f,bd.exact,pl,sl,gap,j,varied,⟨h,f.span,k,a⟩,c,?_,safe⟩,bend,bd⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [ht,openX,k.keep f.span f.chart c,speed] with d i j k r
  exact ⟨i,j,k,r⟩

theorem UprightFamily.build_cost (f : A.UprightFamily X' pos' δ w) (p : 0 < ε)
    (h : ∀ b, (pos' 0 b).2.2 + 1 < H) (gap : A.slack (X' 0) w ε)
    (x : ∀ b, SmallRat2 n (X' 0 b)) (z : ∀ b, SmallRat3 n (pos' 0 b))
    (q : SmallRat n H) (r : SmallRat n ε) :
    ∃ D : A.Parameters, D.H = H ∧ D.Built X' pos' δ w ε ∧
      A.Folded (X' 0) (pos' 0) H (D.low X' pos' 0) ∧
      D.Cost (constructionBits n (Fintype.card R)) := by
  obtain ⟨g,v⟩ := Dyadic.Layout.exists_data (A:=A) x z
  obtain ⟨a,ha⟩ := r.toRat
  obtain ⟨b,hb⟩ := q.toRat
  subst H ε
  exact ⟨_,f.build_grid v p h gap x z q r⟩

end VertexDecision.Cap.Pins
