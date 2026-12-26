import VertexDecision.UniversalProngFork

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

open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block)
open VertexDecision.Universal.Lattice (unit)
open Fabric.Tines (ray rack)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q}

open Wire (Site loc fromAt)
variable {s : Site Q}

def onward (s : Site Q) := Wire.atPort s.1.port (Wire.way s.1.kind s.1.left (s.2.val+1))

def parent (s : Site Q) := if s.1.left then fromAt s else onward s

theorem after (s : Site Q) (i : ℕ) (a : i ≠ 0) (b : i < Wire.extent s.1.kind)
    (e : Wire.prior s.1.kind s.1.left i = s.2.val) :
    Wire.uses u h s (Wire.atPort s.1.port (Wire.way s.1.kind s.1.left i)) := by
  obtain ⟨t,k⟩ := s
  refine .inr (.inl ⟨⟨t,i,b⟩,a,?_,rfl⟩)
  exact congrArg (Sigma.mk t) (Fin.ext e)

theorem outlets (t : Bough.Third s) :
    Wire.uses u h s (onward s) ∧ Wire.uses u h s (Bough.forked s) := by
  have a := t.1
  have b := t.2
  constructor
  · apply after _ _ (by omega)
    · rw [b,a,Wire.extent]
      split <;> decide
    rw [Wire.prior,ite_eq_right (by split at b <;> omega)]
    omega
  apply after _ _ (by decide)
  · rw [a]; decide
  rw [Wire.prior,ite_eq_left (And.intro a rfl),b]

theorem directions (t : Bough.Third s) :
    (fromAt s = loc s + if s.1.left then (0,1) else (1,0)) ∧
    (onward s = loc s + if s.1.left then (-1,0) else (0,1)) ∧
    (Bough.forked s = loc s + if s.1.left then (1,0) else (-1,0)) := by
  have g := s.1.oriented
  rw [t.1,oriented] at g
  simp only [fromAt,loc,onward,Bough.forked,t.1,t.2,Wire.atPort,g]
  cases s.1.left <;> norm_num [Wire.way,Wire.orig,Wire.prior,Wire.fork,east,Pole.ray,Prod.ext_iff] <;> omega

theorem vertical (t : Bough.Third s) : parent s = loc s + (0,1) := by
  rw [parent,(directions t).1,(directions t).2.1]
  cases s.1.left <;> rfl

theorem north (h : 0 < u) (t : Bough.Third s) :
    Bough.stem h (.inr s : Distance.Block Q) = parent s := by
  rw [vertical t]
  let x := Bough.vacant h (.inr s : Distance.Block Q)
  have a : Trace.step (loc s) x := (Bough.gap h (.inr s : Distance.Block Q)).choose_spec.1
  have n : ¬ Wire.uses u h s x := (Bough.gap h (.inr s : Distance.Block Q)).choose_spec.2
  have i : x ≠ fromAt s := fun e => n (.inl e)
  have j : x ≠ onward s := fun e => n (e.symm ▸ (outlets (h:=h) t).1)
  have k : x ≠ Bough.forked s := fun e => n (e.symm ▸ (outlets (h:=h) t).2)
  rw [(directions t).1] at i
  rw [(directions t).2.1] at j
  rw [(directions t).2.2] at k
  change loc s + loc s - x = loc s + (0,1)
  have z := Trace.step_split a
  cases b : s.1.left <;>
    simp only [b,ite_true,Bool.false_eq_true,ite_false,Prod.ext_iff,Prod.fst_add,
      Prod.snd_add,Prod.fst_sub,Prod.snd_sub,ne_eq] at i j k ⊢ <;> omega

theorem wire (h : 0 < u) (t : Bough.Third s) (big : 40000 ≤ L) :
    Ready (Bough.pose h (.inr s : Distance.Block Q)) L (Regular.fork h (.inr s) big).rim
      (position h (.inr s) (parent s)) := by
  rw [← north h t]
  exact regular h _ big

theorem wire_iff (t : Bough.Third s) (big : 40000 ≤ L)
    (e : Trace.step (loc s) q) (a : Wire.uses u h s q) :
    Possible (Regular.fork h (.inr s : Distance.Block Q) big).rim (position h (.inr s) q) ↔
      q = loc s + (0,1) := by
  rw [regular_iff (v:=.inr s) (h:=h) big e a,north h t,vertical t]

end VertexDecision.Universal.Prong

