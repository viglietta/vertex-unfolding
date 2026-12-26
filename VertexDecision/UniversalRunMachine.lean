import VertexDecision.UniversalRunBoard
import VertexDecision.UniversalMount

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Universal

namespace VertexMachine.UniversalRun
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word}

open VertexDecision.Universal (Board Pin XY Short)
open VertexDecision.Trace.Build

theorem singleTape {f : A → Word} (p : Fast w f) :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      ∀ a, x = w a → tape.output = f a := by
  obtain ⟨g,⟨M,c,k,r⟩,ok⟩ := p
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,o,h,e⟩ := r x
  exact ⟨t,y,o,h,fun a s => by rw [e,s]; exact ok a⟩

theorem compressed :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      ∀ a : Counts, x = a.code Binary.number → tape.output = Binary.number a.size :=
  singleTape binaryCountT

namespace Data

def plans (a : Data) (L : ℚ) :=
  pairWords (Binary.number a.height) (encodeList (a.D.welds.map fun e =>
    pairWords (weldCode e) (packet L a.height)))

theorem plansT {a : A → Data} {L : A → ℚ} (h : Fast w fun x => (a x).code) (q : Qval w L) :
    Fast w fun x => (a x).plans (L x) := by
  have m := heightT.via a h
  have p := packetT q m
  exact (emitNat m).pair (Rows.transform (Rows.via weldsT a h)
    (d:=fun x e => pairWords (weldCode e) (packet (L x) (a x).height))
    fun j _ v s => s.pair (p.via j v))

def input (x : Data × ℚ) := pairWords x.1.code (ratWord x.2)

theorem variableT : Fast input fun x => x.1.plans x.2 :=
  plansT (a:=Prod.fst) (L:=Prod.snd) (left (Fast.self input)) (right (Fast.self input))

theorem machine :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      ∀ a : Data, ∀ L : ℚ, x = pairWords a.code (ratWord L) → tape.output = a.plans L := by
  obtain ⟨M,c,k,h⟩ := singleTape variableT
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,r,q⟩ := h x
  exact ⟨t,y,v,r,fun a L => q (a,L)⟩

theorem machine_fixed (L : ℚ) :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      ∀ a : Data, x = a.code → tape.output = a.plans L :=
  singleTape (plansT (a:=id) (Fast.self code) (Param.constant L))

theorem sound (a : Data) {root : Fin a.n} {U K R : Type} {A : VertexDecision.Cap.Pins U K R}
    {C : R → Flare.V2} {k : ℝ}
    (c : ∀ i, Relation.ReflTransGen a.D.adj root i)
    (e : Mount a.D A C k a.height) (h : A.Paper C) : ∃ N, a.D.rigid N :=
  e.extract a.small a.arity c (a.exactHeight ▸ Nat.le_add_right _ 3) h

end Data

end
end VertexMachine.UniversalRun

