import VertexDecision.UniversalBeamLens
import VertexDecision.UniversalBeamHat

noncomputable section
namespace VertexDecision.Universal.Beam
open Flare Ten.End
open PhysicalHinge (cycle occurs take_map nine ten)
open Lock.Plate (Perimeter)
open Supply.Bank (edge input)
open VertexDecision.Universal.Lattice (At read unit rate)
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option Elab.async false
variable {d δ : ℝ} {u : ℤ} {h : 0 < u}

namespace Cap
open Trace.Build (Leads follow)
open Lock.Plate (thin Trail)
def ray : V2 := (3/5,4/5)
def mark (d δ : ℝ) (i : Fin 9) := reset (shape d δ triangle pendant i)
def budget (x : V2) := if x = 0 then limit else (7/50:ℝ)

theorem zero (d δ : ℝ) : mark d δ 0 = 0 := by
  ext <;> norm_num [mark,reset,shape,Ten.End.expand,pendant,triangle,frac,at_zero]

theorem image (d δ : ℝ) : Lock.Plate.corners (hat d δ) = Set.range (mark d δ) := by
  ext z
  simp [Lock.Plate.corners,hat,cycle,mark]

theorem projects (d δ : ℝ) (i : Fin 9) :
    dot2 ray (mark d δ i) = (shape d δ triangle pendant i).2 := by
  simp [ray,dot2,mark,reset]; ring

theorem leads (a : Range d δ) : Leads ray 0 (Lock.Plate.corners (hat d δ)) := by
  rw [image]
  rintro _ ⟨i,rfl⟩ e
  have v : i ≠ 0 := fun t => e (t ▸ zero d δ)
  rw [← zero d δ,projects,projects]
  exact pendant_first a i v

theorem clear (a : Range d δ) (i : Fin 9) (b : i ≠ 0) : mark d δ i ≠ 0 := by
  intro h
  have t := pendant_first a i b
  rw [← projects,← projects,zero,h] at t
  exact (lt_irrefl _ t)

theorem wide (d δ : ℝ) : ExceedsWidth (Lock.Plate.corners (hat d δ)) (7/50) := by
  apply Lock.Plate.test_width
  intro v n bad
  obtain ⟨a,b,c⟩ := hat_pins d δ
  have x := bad _ b _ a
  have y := bad _ c _ a
  rw [abs_le,sub_zero] at x y
  norm_num [dot2] at x y
  have s := sq_le_sq' (show -(7/10:ℝ) ≤ v.1 by linarith) (show v.1 ≤ 7/10 by linarith)
  have t := sq_le_sq' (show -(7/10:ℝ) ≤ v.2 by linarith) (show v.2 ≤ 7/10 by linarith)
  simp only [sq2,dot2] at n
  nlinarith

theorem segment (a : Range d δ) (tiny : δ ≤ 1/10^10) (i : Fin 9) :
    |dot2 ray (mark d δ i)-dot2 ray (mark d δ (i+1))| <
      min (budget (mark d δ i)) (budget (mark d δ (i+1))) := by
  rw [projects,projects]
  apply (pendant_spans a i).trans_le
  have f : τ δ ≤ limit := by unfold τ limit thin; linarith
  by_cases e : i=0 ∨ i=8
  · rw [pendantLimit,ite_eq_left e]
    unfold budget
    split_ifs <;> apply le_min <;> first | exact f | exact a.tiny.trans (by norm_num)
  have p : i ≠ 0 ∧ i+1 ≠ 0 := (by decide : ∀ j : Fin 9, ¬ (j=0 ∨ j=8) → j ≠ 0 ∧ j+1 ≠ 0) i e
  rw [pendantLimit,ite_eq_right e,budget,ite_eq_right (clear a i p.1),budget,
    ite_eq_right (clear a _ p.2)]
  norm_num

theorem fits (a : Range d δ) (tiny : δ ≤ 1/10^10) :
    Lens.Fits (hat d δ) 1 (7/50) budget ray := by
  refine ⟨by unfold ray; scalar_closure,by norm_num [ray,sq2,dot2],zero_lt_one,
    ⟨7/50,by norm_num,wide d δ,by norm_num⟩,by norm_num,?_⟩
  intro x hx y hy e
  let W := fun a b : V2 => |dot2 ray a-dot2 ray b| < min (budget a) (budget b)
  have s := segment a tiny
  have g : Trail W (hat d δ) (mark d δ 0) :=
    ⟨s 0,s 1,s 2,s 3,s 4,s 5,s 6,s 7,s 8,trivial⟩
  exact follow (top a) rfl g hx hy e

end Cap

end VertexDecision.Universal.Beam
