import VertexDecision.UniversalRoomBase

noncomputable section
namespace VertexDecision.Universal.Room
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate unit Member LeadsOf Address StationPart blockAt)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End Ten.Contact
open Travel (Profile Broad)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {z : Slot} {i : Fin 8} {t : Build.Test} {b up : Bool}
    {xs : List V2} {d s δ w : ℝ} {j : Member} {x y p v : V2} {T : Pose}
    {r : Device.Raw u} {large : 10^9 ≤ u} {big : 40000 ≤ L}

open Device (vertical)
open PhysicalHinge (leaf)

theorem key_strict (a : Range d δ) : Strict (Device.key d) := by
  have k := PhysicalHinge.leaf_strict a
  have g : CCW (Device.key d) := by
    intro i j m n
    simpa [Device.key] using k.turns i j m n
  refine ⟨g,?_,by decide⟩
  rw [Set.ncard_range_of_injective (g.distinct (by decide))]
  simp

theorem key_width (d : ℝ) : ExceedsWidth (Ten.End.body (Device.key d)) 1 := by
  intro v h
  by_contra! bad
  have q (i : Fin 7) : Device.key d i ∈ Ten.End.body (Device.key d) := subset_convexHull _ _ (Set.mem_range_self i)
  have f := bad _ (q 4) _ (q 6)
  have g := bad _ (q 6) _ (q 4)
  have i := bad _ (q 2) _ (q 5)
  have j := bad _ (q 5) _ (q 2)
  norm_num [Device.key,leaf,Narrow.profile,dot2] at f g i j
  have a := mul_nonneg (show 0 ≤ 3/5-v.1 by linarith) (show 0 ≤ 3/5+v.1 by linarith)
  have b := mul_nonneg (show 0 ≤ 3/5-v.2 by linarith) (show 0 ≤ 3/5+v.2 by linarith)
  unfold sq2 dot2 at h
  linarith only [a,b,h]

def keyLimit (x : V2) : ℝ := if x = 0 then 6/25 else 1

def keyBase (i : Fin 7) : ℝ := if i=1 ∨ i=2 then 6/25 else 1

theorem key_span (a : Range d δ) : Spans (Device.key d) keyBase := by
  intro i
  fin_cases i <;>
    norm_num [Device.key,leaf,Narrow.profile,keyBase,Fin.reduceFinMk,Fin.reduceAdd,-abs_mul,abs_lt] <;>
    repeat' first | apply And.intro | linarith only [a.pos,a.small]

theorem key_base (a : Range d δ) (T : Pose) (i : Fin 7) :
    keyBase i ≤ min (keyLimit (embed T 0 1 (Device.key d i)))
      (keyLimit (embed T 0 1 (Device.key d (i+1)))) := by
  have g (k : Fin 7) : embed T 0 1 (Device.key d k) = 0 ↔ k = 2 := by
    have e : Device.key d 2 = 0 := by ext <;> norm_num [Device.key,leaf,Narrow.profile]
    simpa only [e,zero_embed] using (Sweep.inj (key_strict a) T 0).eq_iff (a:=k) (b:=2)
  have m : i+1 = 2 ↔ i=1 := by rw [show (2:Fin 7) = 1+1 by decide,add_left_inj]
  simp only [keyLimit,keyBase,g,m]
  split_ifs <;> norm_num <;> tauto

theorem upright (b : Bool) : rational2 (vertical b).v := by
  cases b <;> simp only [vertical,ite_true,ite_false,Bool.false_eq_true,Lock.N] <;> scalar_closure

theorem key_fit (a : Range d δ) (e : Lock.Plate.corners xs = embed (vertical up) 0 1 '' Set.range (Device.key d)) :
    Lens.Fits xs 1 1 keyLimit (vertical up).v ∧ Leads (vertical up).v 0 (Lock.Plate.corners xs) := by
  refine ⟨Sweep.fits e (key_strict a) (key_span a) (upright up) (key_width d)
    (by norm_num) _ (by intro x; unfold keyLimit; split <;> norm_num) (key_base a _),?_⟩
  have q : Device.key d 2 = 0 := by ext <;> norm_num [Device.key,leaf,Narrow.profile]
  rw [e]
  simpa only [q,zero_embed] using Sweep.first (key_span a) (vertical up) 0

end VertexDecision.Universal.Room
