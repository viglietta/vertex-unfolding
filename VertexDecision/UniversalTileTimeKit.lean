import VertexDecision.UniversalTileTimeMachine
import VertexDecision.UniversalStampStencil
import VertexDecision.UniversalRegularOutput

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open Printer
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {h : ∀ i, 0 < u i} {n m : A → ℕ} {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
  {z : ∀ i, Distance.Block (Q i)} {e : ∀ i, Rail (u i) (h i) (Q i)}

open Decor.Time (BaseData finished)
variable {a : ∀ i : Word, Scene i → Bool} {r : ∀ i : Word, BaseData (Stamp.job i)}

def output (x : Word) {a : Scene x → Bool} (s : Stations (Printer.span x) a) : Regular.Output x :=
  Regular.render x (panel (ample x) s)

theorem oriented {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} (big : 40000 ≤ L) {a : Sheet u h Q → Bool} (s : Stations L a)
    (p : PrintOrder (route u h Q).board) :
    (panel big s).orient p = Decor.rankedRole p (sense a) := rfl

theorem rims_eq (x : Word) {a : Scene x → Bool} (s : Stations (Printer.span x) a) :
    (output x s).rims =
      Fabric.staged x (ample x) (Decor.rankedRole (sourceOrder x) (sense a))
        ((panel (ample x) s).other (sourceOrder x)) := by
  simp only [output,Regular.render,Regular.Panel.rims,Fabric.staged,Fabric.printed,oriented]
  rfl

theorem agrees (x : Word) {a : Scene x → Bool}
    (s : Stations (Printer.span x) a) (r : BaseData (Stamp.job x))
    (ok : StationMatch (ample x) s (sourceOrder x) (Decor.select x) r) :
    (finished x (render x a r)).agrees (Regular.Output.kit (output x s)) := by
  have q := render_eq x s r ok
  dsimp only at q
  rw [← rims_eq] at q
  exact Stamp.agreeAt (Printer.supply x) (Decor.select x) (render x a r) (output x s).rims
    (Decor.unique_slots x) q (Decor.printed x) (Printer.tree x) (Printer.reaches x).choose
    (ample x) (output x s).seat

theorem assembled (s : Stamp.Bits id (roles a)) (g : Fast id fun i => (r i).input) :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (finished x (render x (a x) (r x))).output ∧
      ∀ p : Stations (Printer.span x) (a x),
        StationMatch (ample x) p (sourceOrder x) (Decor.select x) (r x) →
        (finished x (render x (a x) (r x))).agrees (Regular.Output.kit (output x p)) := by
  obtain ⟨M,c,k,b⟩ := machine s g
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,j,e,_⟩ := b x
  exact ⟨t,y,v,j,e,fun p => agrees x p (r x)⟩

end VertexDecision.Universal.TileTime
