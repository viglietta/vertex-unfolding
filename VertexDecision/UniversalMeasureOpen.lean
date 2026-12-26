import VertexDecision.UniversalMeasureJaw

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

abbrev Pull := Bool → Bool → ℝ

structure Opens (q : Pull) : Prop where
  base : q false true = 0
  loose : 0 < q false false
  free : ∀ b, 0 < q true b

def common (t : ℝ) : Pull := fun up b => if up || !b then t else 0

theorem uniform (p : 0 < t) : Opens (common t) :=
  ⟨rfl,p,fun b => by simp [common,p]⟩

def addAt (p : V2) (A : Set V2) := (p + ·) '' A

theorem moved {A : Set V2} (e : x ∈ convexHull ℝ (addAt o A)) :
    x-o ∈ convexHull ℝ A := by
  rw [addAt,StrictTree.move_hull (f:=(o + ·)) (by intro x y; simp)] at e
  obtain ⟨y,hy,rfl⟩ := e
  simpa using hy

def jawAt (v : V2) (q : Pull) (up b : Bool) : V2 :=
  (if up then v else 0) + (hand b*q up b,0)

def jaw (d δ : ℝ) (v : V2) (q : Pull) (up b : Bool) :=
  convexHull ℝ (addAt (jawAt v q up b) (Jaw.vertices d δ up b))

def cap (d δ : ℝ) (v : V2) := convexHull ℝ (addAt v (pendantAt d δ))

variable {q : Pull}

theorem upper (a : Range d δ) (p : Opens q) (e : x ∈ jaw d δ v q true b) :
    0 < hand b*(x.1-v.1) ∧ -1/4*(x.2-v.2) < hand b*(x.1-v.1) ∧
      3/2*(x.2-v.2) < hand b*(x.1-v.1) ∧ v.2-21/10 ≤ x.2 := by
  obtain ⟨l,r,g,u⟩ := upper_hull a (moved e)
  have f := p.free b
  cases b <;> norm_num [jawAt,hand] at l r g u ⊢ <;>
    repeat' first | apply And.intro | linarith only [l,r,g,u,f]

theorem lower (a : Range d δ) (e : x ∈ jaw d δ v q false b) :
    q false b ≤ hand b*x.1 ∧ (1/20000000000)*x.2 + q false b ≤ hand b*x.1 ∧
      x.2 ≤ 21/10 := by
  obtain ⟨l,r,g⟩ := lower_hull a (moved e)
  cases b <;> norm_num [jawAt,hand] at l r g ⊢ <;>
    repeat' first | apply And.intro | linarith only [l,r,g]

theorem cap_at (a : Range d δ) (e : x ∈ cap d δ v) :
    |x.1-v.1| ≤ 3/2*(x.2-v.2) ∧ v.2 ≤ x.2 ∧ x.2 ≤ v.2+1/5 := by
  obtain ⟨l,r⟩ := pendant_hull a (moved e)
  simp only [Prod.fst_sub,Prod.snd_sub] at l r
  exact ⟨l,by linarith only [l,abs_nonneg (x.1-v.1)],by linarith only [r]⟩

theorem base_jaw (d δ : ℝ) (v : V2) (p : Opens q) :
    jaw d δ v q false true = convexHull ℝ (Jaw.vertices d δ false true) := by
  simp [jaw,addAt,jawAt,p.base,show ((0,0):V2) = 0 by rfl]

end VertexDecision.Universal.Measure
