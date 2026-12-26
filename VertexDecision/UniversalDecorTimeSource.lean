import VertexDecision.UniversalDecorTimeRole

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Decor.Time
open Cap
set_option maxHeartbeats 120000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word}
  {q : A → Job} {m : A → ℕ}
  {p : ∀ x, Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
  {b : ∀ x, Branch (q x).a.D (q x).d}
  {e : ∀ x, (q x).Strut} {f : ∀ x, (q x).Post}

open Printer VertexDecision.Universal.Lattice.Time.SourceTable
open scoped Classical

def source (x : Word) : Job := ⟨supply x,(supply x).height,select x⟩

theorem originalsT : Fast id (fun x => (sourceOrder x).output) :=
  combinedT Source.generateT pos scaleT

def build {F : Type} [Fintype F] [DecidableEq F] {D : Board F} (p : PrintOrder D)
    (t : F → Bool) : Job := ⟨p.data,p.data.height,ordering p t⟩

theorem build_bits {F : Type} [Fintype F] [DecidableEq F] {D : Board F} (p : PrintOrder D)
    (t : F → Bool) : (build p t).bits = encodeList (p.welds.map fun i => [t i.2]) := by
  have eq : (List.finRange p.data.D.welds.length).map p.data.D.welds.get = p.data.D.welds := by
    apply List.ext_getElem
    · simp
    intro i _ _
    rw [List.getElem_map,List.getElem_finRange]
    rfl
  let f := fun a : Fin p.data.n × Fin p.data.n => [rankedRole p t a.2]
  have h := congrArg (List.map f) eq
  rw [List.map_map] at h
  refine congrArg encodeList (h.trans ?_)
  change (p.welds.map (Prod.map p.rank p.rank)).map (fun i => [t (p.rank.symm i.2)]) = _
  rw [List.map_map]
  refine congrArg (fun g => List.map g p.welds) (funext fun i => ?_)
  change [t (p.rank.symm (p.rank i.2))] = _
  rw [Equiv.symm_apply_apply]

theorem supplyBitsT : Fast id fun x => (source x).bits := by
  have s := Rows.transform (weldRows originalsT)
    (d:=fun x i => [active i.2]) (fun j i h q =>
      activeT (i:=fun x => (i x).2) (right q))
  exact s.change fun x => (build_bits (sourceOrder x) active).symm

theorem sourceT : Fast id (fun x => (source x).input) :=
  supplyT.pair ((Data.heightT.via supply supplyT).pair supplyBitsT)

theorem sourceOutputT : Fast id (fun x => (source x).output) := outputT sourceT

theorem numberTree (a : Data) (f : Weld a.D → Bool) (r : Reach a) (t : (graph a.height f).Tree) :
    (Job.mk a a.height f).numbered.Tree :=
  (Job.mk a a.height f).tree (.inl r.choose) t

theorem sourceTree (x : Word) : (source x).numbered.Tree :=
  numberTree (supply x) (select x) (Printer.reaches x) (printed_tree x (select x))

def Job.correct (q : Job) :=
  q.numbered.Tree ∧
    (∀ i, q.numbered.left (q.strutIndex i) = q.postIndex ((graph q.d q.flip).left i) ∧
      q.numbered.right (q.strutIndex i) = q.postIndex ((graph q.d q.flip).right i)) ∧
    Fintype.card q.Post ≤ q.a.n * (2*q.d+7)

theorem sourceCorrect (x : Word) : (source x).correct :=
  ⟨sourceTree x,(source x).exact,printed_size x⟩

theorem sourceMachine :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (source x).output ∧ (source x).correct := by
  obtain ⟨M,c,k,r⟩ := singleTape sourceOutputT
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,s,g⟩ := r x
  exact ⟨t,y,v,s,g x rfl,sourceCorrect x⟩

end VertexDecision.Universal.Decor.Time
