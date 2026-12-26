import VertexDecision.UniversalDecorTimePins

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Decor.Time
open Cap
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word}
  {q : A → Job} {m : A → ℕ}
  {p : ∀ x, Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
  {b : ∀ x, Branch (q x).a.D (q x).d}
  {e : ∀ x, (q x).Strut} {f : ∀ x, (q x).Post}

open Tilt Flare

structure Request where
  job : Job
  base : BaseData job
  span : ℚ

namespace Request

def input (r : Request) := pairWords r.job.input (pairWords r.base.input (ratWord r.span))
def output (r : Request) := r.base.output r.span

def agrees (r : Request) (k : Kit r.job.Post r.job.Strut) : Prop :=
  k.graph = r.job.links ∧
  (∀ i, (r.base.plate r.span i).map real2 = k.list i) ∧
  (∀ j, real2 (r.base.pin r.span j) = k.joint j)

theorem matched (r : Request) (B : Base r.job.flip) (f : r.base.Matches B)
    (a : Sound r.job.a.D) (t : r.job.a.D.graph.Tree) (root : Fin r.job.a.n)
    (lo : 40000 ≤ r.span) (scale : r.job.Post → ℝ) :
    r.agrees (kit root a t B lo r.job.d scale) :=
  ⟨rfl,r.base.plate_eq f _,r.base.pin_eq f _⟩

theorem compiled : Fast input output :=
  decorateT (q:=job) (s:=base) (L:=span) (left (Fast.self input))
    (left (right (Fast.self input))) (right (right (Fast.self input)))

theorem assembled :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      ∀ r : Request, x = r.input → tape.output = r.output ∧
        ∀ (B : Base r.job.flip), r.base.Matches B →
        ∀ (a : Sound r.job.a.D) (g : r.job.a.D.graph.Tree) (root : Fin r.job.a.n)
          (lo : 40000 ≤ r.span) (scale : r.job.Post → ℝ),
          r.agrees (kit root a g B lo r.job.d scale) := by
  obtain ⟨M,c,k,b⟩ := singleTape compiled
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,s,g⟩ := b x
  exact ⟨t,y,v,s,fun r eq => ⟨g r eq,r.matched⟩⟩

end Request

end VertexDecision.Universal.Decor.Time
