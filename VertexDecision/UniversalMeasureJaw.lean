import VertexDecision.UniversalMeasureBounds

noncomputable section
namespace VertexDecision.Universal.Measure
open Flare Ten.End UniversalWrite
open Lock.Plate (hand)
open PhysicalHinge (Direct turn turn_view turn_direct shift shift_view shift_direct)
open Ten.World (Pose)
open Branches (Turn)
open Supply.Bank (input)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false

variable {d δ t : ℝ} {u : ℤ} {x y o v w : V2} {up b : Bool}

theorem upper_edge (a : Range d δ) (p : x ∈ Jaw.vertices d δ true b) :
    -1/4*x.2 ≤ hand b*x.1 ∧ 3/2*x.2 ≤ hand b*x.1 ∧ -21/10 ≤ x.2 := by
  obtain ⟨y,l,rfl⟩ := p
  change y ∈ Set.range (Jaw.upper d δ b) at l
  obtain ⟨i,rfl⟩ := l
  have q := mul_nonneg a.pos.le a.bend_pos.le
  have r := mul_le_mul_of_nonneg_left a.bend_hi a.pos.le
  cases b <;> fin_cases i <;>
    norm_num [Jaw.toBoard,hand,Jaw.upper,upperR,upperL,shape,Ten.End.expand,jawR,jawL,
      Ten.End.front,pointed,frac,bend,Fin.reduceFinMk,Fin.reduceAdd] <;>
    repeat' first | apply And.intro | linarith only [a.pos,a.small,a.bend_hi,a.bend_pos,q,r]

theorem linear {A : Set V2} {r s : ℝ}
    (f : ∀ y ∈ A, r*y.2 ≤ s*y.1) (p : x ∈ convexHull ℝ A) :
    r*x.2 ≤ s*x.1 := by
  have h := hull_bound (n:=(-s,r)) (r:=0) (fun y hy => by
    simp only [dot2]; linarith only [f y hy]) p
  simp only [dot2] at h
  linarith only [h]

theorem upper_hull (a : Range d δ) (p : x ∈ convexHull ℝ (Jaw.vertices d δ true b)) :
    0 ≤ hand b*x.1 ∧ -1/4*x.2 ≤ hand b*x.1 ∧ 3/2*x.2 ≤ hand b*x.1 ∧ -21/10 ≤ x.2 := by
  have l := linear (fun _ e => (upper_edge a e).1) p
  have r := linear (fun _ e => (upper_edge a e).2.1) p
  exact ⟨by linarith only [l,r],l,r,hull_depth (fun _ e => (upper_edge a e).2.2) p⟩

theorem lower_hull (a : Range d δ) (p : x ∈ convexHull ℝ (Jaw.vertices d δ false b)) :
    0 ≤ hand b*x.1 ∧ (1/20000000000)*x.2 ≤ hand b*x.1 ∧ x.2 ≤ 21/10 := by
  have l := linear (r:=0) (s:=hand b) (fun _ e => by
    rw [zero_mul]; exact (Jaw.limit a b e).1) p
  rw [zero_mul] at l
  exact ⟨l,linear (fun _ e => (Jaw.limit a b e).2.1) p,
    hull_heights (fun _ e => (Jaw.limit a b e).2.2) p⟩

end VertexDecision.Universal.Measure
