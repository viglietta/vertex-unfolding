import VertexDecision.UniversalProngBase

noncomputable section
namespace VertexDecision.Universal.Prong
open Flare Trace.Build Tilt
open Trace hiding pin
open Ten.World (Pose)
open Fabric.Tines (point shape pin outline)
open Lock.Plate (StrictSide)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {T : Pose} {r : ℝ} {L : ℚ} {p q : Pt}

def Ahead (xs : List V2) (f : V2 → P2) (a : V2) :=
  ∀ x ∈ Lock.Plate.corners xs, x ≠ a → (real2 (f a)).1 < (real2 (f x)).1

def Ready (T : Pose) (r : ℝ) (xs : List V2) (a : V2) :=
  PatternFit xs 1 (3/4) (budget T r) (Lens.applyTo T.v) ∧
  Ahead xs (Lens.applyTo T.v) a

theorem exact_tile (hr : ScalarQ r) (i : Fin 10) : rational2 (Ten.Fork.tile r i) := by
  have h : ScalarQ (1/r) := .div .one hr
  have u : ScalarQ (Ten.Fork.U (1/r)) := by unfold Ten.Fork.U; scalar_closure
  have v : ScalarQ (Ten.Fork.V (1/r)) := by unfold Ten.Fork.V; scalar_closure
  have z : ScalarQ (Ten.Fork.Z (1/r)) := by unfold Ten.Fork.Z; scalar_closure
  fin_cases i <;> simp only [Ten.Fork.tile,Ten.Fork.vertex] <;> scalar_closure

theorem exact_shape (hr : ScalarQ r) (u : rational2 T.u) (v : rational2 T.v)
    (x : V2) (e : x ∈ Lock.Plate.corners (outline T r)) : rational2 x := by
  rw [Fabric.Tines.corners] at e
  obtain ⟨i,rfl⟩ := e
  obtain ⟨a,b⟩ := exact_tile hr i
  obtain ⟨c,d⟩ := u
  obtain ⟨e,f⟩ := v
  unfold point embed Lock.place
  scalar_closure

theorem prototype (big : 40000 ≤ r) (hr : ScalarQ r) (u : rational2 T.u) (v : rational2 T.v) :
    Ready T r (outline T r) (point T r (pin none)) := by
  have a := exact_shape hr u v
  refine ⟨(fits big v).fit a, fun x hx ne => ?_⟩
  have e (z : V2) (hz : z ∈ shape T r) :
      (real2 (Lens.applyTo T.v z)).1 = dot2 T.v z := by
    have g := Lens.exact_lens v (a z (by rw [Fabric.Tines.corners]; exact hz))
    rw [Lens.applyTo,Lens.convert g]
    rfl
  rw [Fabric.Tines.corners] at hx
  rw [e _ (Set.mem_range_self _), e _ hx]
  exact first T big x hx ne

theorem axes (e : Trace.step p q) (flip : Bool) :
    rational2 (Fabric.view e flip false).u ∧ rational2 (Fabric.view e flip false).v := by
  have t (z : XY) : rational2 (realPt z) := ⟨⟨(z.1:ℚ),by simp [realPt]⟩,⟨(z.2:ℚ),by simp [realPt]⟩⟩
  have g (z : XY) : rational2 (-realPt z) := ⟨(t z).1.neg,(t z).2.neg⟩
  cases flip
  · exact ⟨t _,g _⟩
  exact ⟨g _,g _⟩

theorem mounted (big : 40000 ≤ L) (e : Trace.step p q) (flip : Bool) :
    let T := Fabric.view e flip false
    Ready T L (outline T L) (point T L (pin none)) :=
  prototype (by exact_mod_cast big : (40000:ℝ) ≤ L) ⟨L,rfl⟩ (axes e flip).1 (axes e flip).2

end VertexDecision.Universal.Prong

