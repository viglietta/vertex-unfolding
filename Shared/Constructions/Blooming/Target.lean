import Blooming.Reduction
import Blooming.SearchReal
import Bloom.Long

namespace Bloom.Target
open Complexity Spatial Search
noncomputable section
variable {n m : Nat} {A : Type}

def natural (k : Nat) : Word :=
  let bits := k.log2+1
  List.replicate bits true ++ false :: (List.range bits).map k.testBit

def scalar (q : ℚ) : Word :=
  decide (q.num < 0) :: natural q.num.natAbs ++ natural q.den

abbrev PointQ := ℚ × ℚ × ℚ
def point (p : PointQ) : Word := scalar p.1 ++ scalar p.2.1 ++ scalar p.2.2
def real (p : PointQ) : V := (p.1,p.2.1,p.2.2)
def code (r : Packet n) (vs : List PointQ) : Word :=
  natural n ++ natural vs.length ++ vs.flatMap point ++
    (List.finRange (n+1)).flatMap (fun f =>
      (List.finRange 3).flatMap (fun i => scalar (r.data (.inl (f,i)))) ++
      scalar (r.data (.inr (.inl f)))) ++
    (List.finRange n).flatMap (fun j =>
      natural (r.tree.parent j).val ++
      (List.finRange 3).flatMap (fun i => scalar (r.data (.inr (.inr (j,i))))))

structure Drawing (n : Nat) where
  solid : Solid n
  packet : Packet n
  vertices : List PointQ
  exactList : ∀ x, x ∈ vertices.map real ↔ solid.vertex x
  correct : Represents packet solid
  promise : solid.Promise

def Drawing.word (d : Drawing n) := code d.packet d.vertices
def Wins (d : Drawing n) (mode : Mode) := Motion.Success (legal d.solid mode)

def Member (mode : Mode) : Prop :=
  ∃ L : Language, Bridge.TapeSpace.InPSPACE L ∧ ∀ {j}, ∀ d : Drawing j, L d.word ↔ Wins d mode

def Hard (mode : Mode) : Prop :=
  ∀ L : Language, Bridge.TapeSpace.InPSPACE L →
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ j, ∃ d : Drawing j, d.word = f w ∧ (L w ↔ Wins d mode)

def Complete (mode : Mode) : Prop := Member mode ∧ Hard mode
def Goal : Prop := ∀ mode, Complete mode

structure Transfer (t : Logic.Test m A) (d : Drawing n) where
  setup : Deployment t d.solid.motion
  block : Barriers t d.solid.motion

theorem answer {t : Logic.Test m A} {d : Drawing n} (g : Transfer t d)
    {R : Logic.Word m → Logic.Word m → Prop} {s f : Logic.Word m}
    (model : Logic.Graph t R s f) (mode : Mode) : Puzzle t ↔ Wins d mode := by
  have e := equivalence model g.setup g.block d.solid.safe
  cases mode with
  | strict => exact e.2.1
  | weak => exact e.2.1.trans e.2.2

open MachineGraph

def Compiler : Prop :=
  ∀ (M : Machine) (c k : Nat), Bridge.TapeSpace.Fits M (powerBound c k) →
    ∃ f : Word → Word, PolyTime f ∧ ∀ w,
      ∃ j, ∃ d : Drawing j, d.word = f w ∧ Nonempty (Transfer (tests M c k w) d)

theorem reduction (build : Compiler) (L : Language) (h : Bridge.TapeSpace.InPSPACE L) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w,
      ∃ j, ∃ d : Drawing j, d.word = f w ∧ ∀ mode, L w ↔ Wins d mode := by
  obtain ⟨M,⟨_,_,⟨c,k,b⟩,fit⟩,ok⟩ := h
  have hf : Bridge.TapeSpace.Fits M (powerBound c k) :=
    fun w t => Nat.le_trans (fit w t) (b w.length)
  obtain ⟨f,fast,good⟩ := build M c k hf
  refine ⟨f,fast,fun w => ?_⟩
  obtain ⟨j,d,eq,⟨g⟩⟩ := good w
  refine ⟨j,d,eq,fun mode => ?_⟩
  exact (ok w).trans ((computation M c k w hf).trans (answer g (programGraph ..) mode))

theorem hardness (build : Compiler) (mode : Mode) : Hard mode := by
  intro L h
  obtain ⟨f,t,g⟩ := reduction build L h
  refine ⟨f,t,fun w => ?_⟩
  obtain ⟨j,d,e,ans⟩ := g w
  exact ⟨j,d,e,ans mode⟩

theorem conditional (build : Compiler) (upper : ∀ mode, Member mode) : Goal :=
  fun mode => ⟨upper mode,hardness build mode⟩

def fee (i : Fin n) (s z : Pose n) := if s i = z i then 0 else 1

theorem long {k : Nat} {d : Solid n} (block : Barriers (Long.test k) d.motion)
    (i : Fin n) (selector : ∀ s, (block.view s).bits.z = s i) {l : Nat}
    (p : Count (Motion.Arc d.motion.Weak) (fee i) (folded n) (flat n) l) : 2^k+1 ≤ l := by
  have eq : fee i = Trace.meter block.view Logic.toll := by
    funext x y
    simp [fee,Trace.meter,Logic.toll,selector]
  rw [eq] at p
  obtain ⟨j,q,le⟩ := block.turns (Long.graph k) p
  exact Nat.le_trans ((Long.lengths k j).mp q) le

end
end Bloom.Target
