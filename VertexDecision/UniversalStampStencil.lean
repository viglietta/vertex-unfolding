import VertexDecision.UniversalStampMachine
import VertexDecision.UniversalSpliceStencil

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Stamp
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)

set_option maxHeartbeats 170000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open VertexDecision.Universal.Lattice.Time.SourceTable (scale)
open Decor.Time (BaseData finished)
open Decor (stencil Seating)
open scoped Classical

def issued (x : Word) (g : Fin (Printer.supply x).n → Bool) (r : BaseData (job x)) :=
  finished x (template x g r)

theorem packedT {g : ∀ x, Fin (Printer.supply x).n → Bool}
    {r : ∀ x, BaseData (job x)} (s : Bits id g) (h : Fast id fun x => (r x).input) :
    Fast id fun x => (issued x (g x) (r x)).output :=
  Decor.Time.finishedT (templateT s h)

open Decor.Time (Request Job)
open Decor (Weld Sound Rims)

theorem agreeAt (d : Data) (f : Weld d.D → Bool) (r : BaseData (Job.mk d d.height f))
    (b : Rims f) (c : Exclusive.Clear d.D.pins) (m : Exact d f r b c)
    (a : Sound d.D) (t : d.D.graph.Tree) (root : Fin d.n)
    {L : ℚ} (big : 40000 ≤ L) (s : Seating b a L) :
    (Request.mk (Job.mk d d.height f) r L).agrees (s.full root t c big d.height) :=
  (Request.mk (Job.mk d d.height f) r L).matched (b.base c) m a t root big (s.scale d.height)

theorem actual (x : Word) (g : Fin (Printer.supply x).n → Bool)
    (rest : ∀ i, Decor.powered x i = false → Outline (Printer.supply x).D (scale x) i)
    (r : BaseData (job x)) (e : Complete (job x) (scale x) (Decor.powered x) rest r)
    (s : Seating (staged x (Printer.ample x) g rest) (Decor.printed x) (Printer.span x)) :
    (issued x g r).agrees (stencil x s) :=
  agreeAt (Printer.supply x) (Decor.select x) (template x g r)
    (staged x (Printer.ample x) g rest) (Decor.unique_slots x) (template_eq x g rest r e)
    (Decor.printed x) (Printer.tree x) (Printer.reaches x).choose (Printer.ample x) s

theorem assembled {g : ∀ x, Fin (Printer.supply x).n → Bool}
    {r : ∀ x, BaseData (job x)} (s : Bits id g) (h : Fast id fun x => (r x).input) :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (issued x (g x) (r x)).output ∧
      ∀ rest, Complete (job x) (scale x) (Decor.powered x) rest (r x) →
      ∀ a : Seating (staged x (Printer.ample x) (g x) rest) (Decor.printed x) (Printer.span x),
        (issued x (g x) (r x)).agrees (stencil x a) := by
  obtain ⟨M,c,k,u⟩ := singleTape (packedT s h)
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,p,j⟩ := u x
  exact ⟨t,y,v,p,j x rfl,fun rest => Stamp.actual x (g x) rest (r x)⟩

end VertexDecision.Universal.Stamp
