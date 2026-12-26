import VertexDecision.UniversalRegularAxis

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Sheet Frame route)
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q} {x : XY}
set_option synthInstance.maxSize 16384

open scoped Classical

def Arrives (v : Distance.Block Q) (i : Fin 4) (e : Rail u h Q) (f : Bool) :=
  Block.cell v = socket e f ∧ realPt (other e f - socket e f) = axis i

def reaches (h : 0 < u) (v : Distance.Block Q) (i : Fin 4) :=
  ∃ t : Rail u h Q × Bool, Arrives v i t.1 t.2

theorem detect (v : Distance.Block Q) (i : Fin 4) {e g : Rail u h Q} {f k : Bool}
    (l : Arrives v i e f) (r : Arrives v i g k) : e = g ∧ f = k := by
  have a : socket e f = socket g k := l.1.symm.trans r.1
  have b : other e f = other g k := by
    have u := l.2.trans r.2.symm
    rw [a] at u
    have t : other e f - socket g k = other g k - socket g k := by
      exact Prod.ext (Int.cast_injective (α:=ℝ) (congrArg Prod.fst u))
        (Int.cast_injective (α:=ℝ) (congrArg Prod.snd u))
    simpa using congrArg (fun z => z + socket g k) t
  have t : Rail.tip e f = Rail.tip g k := by
    rw [lines _ _ _ l.1,lines _ _ _ r.1,b]
  obtain rfl := Rail.injective t
  refine ⟨rfl,?_⟩
  cases f <;> cases k
  · rfl
  · exact (near_end (Rail.adj e) h t).elim
  · exact (near_end (Rail.adj e) h t.symm).elim
  rfl

def mask (sense : Sheet u h Q → Bool) (v : Distance.Block Q) : Mask := fun i =>
  if k : reaches h v i then some (sense (edge k.choose.1) ^^ k.choose.2) else none

theorem use_side (sense : Sheet u h Q → Bool) {i : Fin 4} {f : Bool}
    (a : Arrives v i e f) : mask sense v i = some (sense (edge e) ^^ f) := by
  have k : reaches h v i := ⟨(e,f),a⟩
  rw [mask,dite_eq_left k]
  obtain ⟨l,r⟩ := detect _ _ k.choose_spec a
  rw [l,r]

theorem filled (sense : Sheet u h Q → Bool) (v : Distance.Block Q) (i : Fin 4) :
    (mask sense v i).isSome = decide (reaches h v i) := by
  unfold mask
  split <;> simp_all

def simple (h : 0 < u) (v : Distance.Block Q) :=
  ∃ i j : Fin 4, ∀ k, reaches h v k → k = i ∨ k = j

theorem few (sense : Sheet u h Q → Bool) (s : simple h v) : Few (mask sense v) := by
  obtain ⟨i,j,q⟩ := s
  unfold Few
  rw [filled,filled,filled,filled]
  have a := q 0
  have b := q 1
  have c := q 2
  have d := q 3
  by_cases p : reaches h v 0 <;> by_cases w : reaches h v 1 <;>
    by_cases z : reaches h v 2 <;> by_cases u : reaches h v 3 <;>
    simp [p,w,z,u] at a b c d ⊢ <;> omega

end VertexDecision.Universal.Regular
