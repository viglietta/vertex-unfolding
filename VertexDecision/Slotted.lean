import VertexDecision.SlotTest

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Flare.Plane Filter _root_.Topology
open scoped Classical

variable {V T P : Type} (L : Outline V T P) (special : P) (low : V → V2)
variable (h : Side T → V2) (mouth : Bool → P → Bool → V2)
variable (z : Bool × P → V2)

def wallHub (b : Bool) (p : P) := h (L.wall (host special b p))

structure Slotted : Prop where
  hubs : L.Hubs low h
  start : ∀ b p, 0 < Cell.turn (L.atLow low (L.wall (host special b p)))
    (mouth b p false) (L.wallHub special h b p)
  finish : ∀ b p, 0 < Cell.turn (mouth b p true)
    (L.atLow low (turn (L.wall (host special b p)))) (L.wallHub special h b p)
  gap : ∀ p, p ≠ special → 0 < Cell.turn (mouth false p true) (mouth true p false)
    (L.wallHub special h true p)
  fan : ∀ b p, Cell.Fan (z (b,p)) (mouth b p false) (mouth b p true) (L.wallHub special h b p)

variable {L special low h mouth z} {t : Bool → P → Bool → ℝ}

private theorem slotRoute_positive (hubpos : L.Hubs low h) {w : Option P} {a b : ℝ} (e : a < b) :
    0 < Cell.turn (L.slotRoute low w a) (L.slotRoute low w b) (h (L.wall w)) := by
  have p := (hubpos.inner (L.wall w)).1.1
  have q : Cell.turn (L.slotRoute low w a) (L.slotRoute low w b) (h (L.wall w)) =
      (b-a)*Cell.turn (h (L.wall w)) (L.atLow low (L.wall w))
        (L.atLow low (turn (L.wall w))) := by
    simp [Cell.turn,det,slotRoute,shift]; ring
  rw [q]
  exact mul_pos (sub_pos.mpr e) p

theorem SlotTest.slotted (test : L.SlotTest special low mouth t) (hubpos : L.Hubs low h)
    (fan : ∀ b p, Cell.Fan (z (b,p)) (mouth b p false) (mouth b p true)
      (L.wallHub special h b p)) : L.Slotted special low h mouth z := by
  refine ⟨hubpos,fun b p => ?_,fun b p => ?_,fun p np => ?_,fan⟩
  · rw [test.place]
    simpa [slotRoute,shift,wallHub] using
      slotRoute_positive (w := host special b p) hubpos (test.start b p)
  · rw [test.place]
    simpa [slotRoute,shift,wallHub] using
      slotRoute_positive (w := host special b p) hubpos (test.finish b p)
  · rw [test.place,test.place]
    simpa [host,np,wallHub] using slotRoute_positive (w := some p) hubpos (test.gap p np)

def incut (a b u : V2) (d : ℝ) := shift ((2:ℝ)⁻¹ • (a+b)) u d

private theorem incut_fan {a b u : V2} {d : ℝ} (p : 0 < Cell.turn a b u)
    (hd : 0 < d) (ed : d < 1) : Cell.Fan (incut a b u d) a b u := by
  have e : Cell.turn (incut a b u d) a b = d*Cell.turn a b u := by
    simp [incut,shift,Cell.turn,det]; ring
  have g : Cell.turn (incut a b u d) b u = (1-d)*Cell.turn a b u/2 := by
    simp [incut,shift,Cell.turn,det]; ring
  have j : Cell.turn (incut a b u d) u a = (1-d)*Cell.turn a b u/2 := by
    simp [incut,shift,Cell.turn,det]; ring
  unfold Cell.Fan
  rw [e,g,j]
  exact ⟨mul_pos hd p,half_pos (mul_pos (sub_pos.mpr ed) p),
    half_pos (mul_pos (sub_pos.mpr ed) p)⟩

def centersAt (L : Outline V T P) (special : P) (h : Side T → V2)
    (mouth : Bool → P → Bool → V2) (d : ℝ) (bp : Bool × P) :=
  incut (mouth bp.1 bp.2 false) (mouth bp.1 bp.2 true) (L.wallHub special h bp.1 bp.2) d

theorem SlotTest.incut (test : L.SlotTest special low mouth t) (hubpos : L.Hubs low h)
    {d : ℝ} (hd : 0 < d) (ed : d < 1) :
    L.Slotted special low h mouth (L.centersAt special h mouth d) := by
  apply test.slotted hubpos
  intro b p
  refine incut_fan ?_ hd ed
  rw [test.place,test.place]
  exact slotRoute_positive hubpos (test.length b p)

theorem Slotted.keep [Finite P] [Finite T]
    {v : ℝ → V → V2} {u : ℝ → Side T → V2} {m : ℝ → Bool → P → Bool → V2}
    {x : ℝ → Bool × P → V2}
    (good : L.Slotted special (v 0) (u 0) (m 0) (x 0))
    (cv : ∀ i, Continuous (fun d => v d i)) (cu : ∀ i, Continuous (fun d => u d i))
    (cm : ∀ b p i, Continuous (fun d => m d b p i))
    (cx : ∀ bp, Continuous (fun d => x d bp)) :
    ∀ᶠ d in 𝓝 (0:ℝ), L.Slotted special (v d) (u d) (m d) (x d) := by
  have s : ∀ᶠ d in 𝓝 (0:ℝ), ∀ b p, 0 < Cell.turn
      (L.atLow (v d) (L.wall (host special b p))) (m d b p false)
      (L.wallHub special (u d) b p) := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun p =>
      Cell.keep_pos ?_ (good.start b p)
    unfold atLow wallHub Cell.turn det
    fun_prop
  have f : ∀ᶠ d in 𝓝 (0:ℝ), ∀ b p, 0 < Cell.turn (m d b p true)
      (L.atLow (v d) (turn (L.wall (host special b p))))
      (L.wallHub special (u d) b p) := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun p =>
      Cell.keep_pos ?_ (good.finish b p)
    unfold atLow wallHub Cell.turn det
    fun_prop
  have g : ∀ᶠ d in 𝓝 (0:ℝ), ∀ p, p ≠ special → 0 < Cell.turn (m d false p true)
      (m d true p false) (L.wallHub special (u d) true p) := by
    refine eventually_all.mpr fun p => ?_
    by_cases ne : p ≠ special
    · have ok : ∀ᶠ d in 𝓝 (0:ℝ), 0 < Cell.turn (m d false p true)
          (m d true p false) (L.wallHub special (u d) true p) := by
        refine Cell.keep_pos ?_ (good.gap p ne)
        unfold wallHub Cell.turn det
        fun_prop
      exact ok.mono fun _ e _ => e
    exact Eventually.of_forall fun _ e => (ne e).elim
  have fan : ∀ᶠ d in 𝓝 (0:ℝ), ∀ b p, Cell.Fan (x d (b,p)) (m d b p false)
      (m d b p true) (L.wallHub special (u d) b p) := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun p => ?_
    unfold Cell.Fan
    refine (Cell.keep_pos ?_ (good.fan b p).1).and
      ((Cell.keep_pos ?_ (good.fan b p).2.1).and (Cell.keep_pos ?_ (good.fan b p).2.2))
    all_goals simp only [wallHub,Cell.turn,det]; fun_prop
  filter_upwards [good.hubs.keep cv cu,s,f,g,fan] with d a b c e i
  exact ⟨a,b,c,e,i⟩

theorem SlotTest.generic [Fintype P] [Finite T] {J : Type} [Finite J] {K : Subfield ℝ}
    (test : L.SlotTest special low mouth t) (hubpos : L.Hubs low h)
    (qh : ∀ i, Cell.Defined K (h i)) (qm : ∀ b p i, Cell.Defined K (mouth b p i))
    (seen : J → ℝ) {d : ℝ} (hd : 0 < d) (ed : d < 1) (kd : d ∈ K) :
    ∃ x : Bool × P → V2, (∀ bp, Cell.Defined K (x bp)) ∧
      Function.Injective (fun bp => (x bp).1) ∧ (∀ bp j, (x bp).1 ≠ seen j) ∧
      L.Slotted special low h mouth x := by
  let y := L.centersAt special h mouth d
  have q (bp : Bool × P) : Cell.Defined K (y bp) := by
    have half : (2:ℝ)⁻¹ ∈ K := K.inv_mem (by rw [← one_add_one_eq_two]; exact K.add_mem K.one_mem K.one_mem)
    have center := ((qm bp.1 bp.2 false).add (qm bp.1 bp.2 true)).scale half
    exact center.add (((qh _).sub center).scale kd)
  apply Cell.nudge_generic K y seen q (L.Slotted special low h mouth)
  intro r
  exact Slotted.keep (v := fun _ => low) (u := fun _ => h) (m := fun _ => mouth)
    (x := Cell.nudge y r) (by simpa [y] using test.incut hubpos hd ed)
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun _ _ _ => continuous_const) (fun _ => by unfold Cell.nudge; fun_prop)

end VertexDecision.Cap.Outline
