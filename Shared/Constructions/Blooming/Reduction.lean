import Blooming.Circuit
import Bloom.Digits
import Bloom.LogicWalk
import Bloom.Trace

namespace Bloom

theorem Walk.concat {α : Type} {R : α → α → Prop} {x y z : α}
    (p : Walk R x y) (q : Walk R y z) : Walk R x z := by
  induction p with
  | stay => exact q
  | step e _ ih => exact .step e (ih q)

open Logic Motion
variable {n m : Nat} {T M V A : Type}
def Puzzle (t : Test m A) := ∃ x y, Entry t x ∧ Walk (Edit t) x y ∧ Exit t y

structure Deployment (t : Test m A) (d : Motion n T M V) where
  atWork : State m A → Pose n
  enter : ∀ b, Entry t b → Walk (Arc d.Strict) (folded n) (atWork b)
  move : ∀ b c, Edit t b c → Arc d.Strict (atWork b) (atWork c)
  leave : ∀ c, Exit t c → Walk (Arc d.Strict) (atWork c) (flat n)

structure Barriers (t : Test m A) (d : Motion n T M V) where
  view : Pose n → Trace.View (State m A)
  side : Pose n → Prop
  initial : ∀ h, (view (folded n)).flag h = false
  final : ∀ h, (view (flat n)).flag h = true
  localTests : Trace.Rules (Arc d.Weak) view side (Entry t) (Exit t) (Ordinary t) Change

variable {d : Motion n T M V} {t : Test m A} {Adj : Word m → Word m → Prop} {s f : Word m}

theorem Deployment.realize (h : Deployment t d) (p : Puzzle t) : Success d.Strict := by
  obtain ⟨x,y,a,w,b⟩ := p
  have mid : Walk (Arc d.Strict) (h.atWork x) (h.atWork y) := by
    clear a b
    induction w with
    | stay => exact .stay _
    | step e _ ih => exact .step (h.move _ _ e) ih
  exact (h.enter _ a).concat (mid.concat (h.leave _ b))

theorem Barriers.decode (h : Barriers t d) (g : Graph t Adj s f)
    (p : Success d.Weak) : Puzzle t :=
  Trace.extract_edits h.localTests entry_ordinary (disjoint g.bounds) h.initial h.final p

theorem Barriers.turns (h : Barriers t d) (g : Graph t Adj s f) {k : Nat}
    (p : Count (Arc d.Weak) (Trace.meter h.view toll) (folded n) (flat n) k) :
    ∃ j, Count Adj (fun _ _ => 1) s f j ∧ j ≤ k := by
  obtain ⟨x,y,j,a,w,b,le⟩ := Trace.extract_count h.localTests entry_ordinary
    (disjoint g.bounds) h.initial h.final p
  exact ⟨j,project_count g a w b,le⟩

theorem equivalence (g : Graph t Adj s f) (forward : Deployment t d) (reverse : Barriers t d)
    (safe : d.Clear (d.clock.rest (folded n))) :
    (Walk Adj s f ↔ Puzzle t) ∧ (Puzzle t ↔ Success d.Strict) ∧ (Success d.Strict ↔ Success d.Weak) :=
  ⟨walk_iff_edits g,⟨forward.realize,fun p => reverse.decode g (d.success_weak safe p)⟩,
    ⟨d.success_weak safe,fun p => forward.realize (reverse.decode g p)⟩⟩

namespace MachineGraph
open Complexity SAT Bridge Bridge.Sim
def program (n : Nat) (I F : CNF) := (circuit I F n).test (tagS n) (tagT n)

theorem programGraph (n : Nat) (I F : CNF) :
    Logic.Graph (program n I F) (MachineGraph.Adj I F) (start n) (stop n) := by
  exact (circuit I F n).graph _ _ _ _ _ (fun x y => circuit_eval x y I F) symm
    (.inl ⟨rfl,.inl rfl⟩) (.inl ⟨rfl,.inr (.inl rfl)⟩) (by simp [start]) (by simp [stop])
    uniqueS uniqueT

def tests (M : Machine) (c k : Nat) (w : Complexity.Word) :=
  program (size M (width c k w)) (initFormula M c k w) (formula M c k w)

theorem computation (M : Machine) (c k : Nat) (w : Complexity.Word)
    (fit : TapeSpace.Fits M (powerBound c k)) :
    Accepts M w ↔ Puzzle (tests M c k w) :=
  (run M c k w fit).symm.trans (walk_iff_edits (programGraph ..))

theorem every_language (L : Language) (h : TapeSpace.InPSPACE L) :
    ∃ (M : Machine) (c k : Nat), ∀ w, L w ↔ Puzzle (tests M c k w) := by
  obtain ⟨M,⟨_,_,⟨c,k,b⟩,fit⟩,ok⟩ := h
  have hf : TapeSpace.Fits M (powerBound c k) :=
    fun w t => Nat.le_trans (fit w t) (b w.length)
  exact ⟨M,c,k,fun w => (ok w).trans (computation M c k w hf)⟩

end MachineGraph
end Bloom
