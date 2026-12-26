import VertexDecision.UniversalBeamPanel

noncomputable section
namespace VertexDecision.Universal.Manufacture
open Flare Trace.Build Ten.World Tilt
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option Elab.async false
open Cap.Pins FrameRecover Variants Printer
open Bloom.Search.Binary.Gen Complexity
open Lattice.Time.SourceTable (pos big grid)
open Decor (Plates)

def table (x : Word) := Beam.panel (pos x) (grid x).equations (big x) (ample x)

def print (x : Word) : Regular.Output x := Regular.render x (table x)

def assembly (x : Word) := Regular.Output.kit (print x)

theorem small (x : Word) (i : Plates x) : ((assembly x).list i).length ≤ 10 :=
  Regular.Output.sides (print x) i

theorem flags (x : Word) :
    Fintype.card (assembly x).Flag ≤ 10 * ((supply x).n * (2 * (supply x).height + 7)) :=
  Decor.total x (print x).seat (print x).width

theorem sound (x : Word) {f} (p : (assembly x).Placed f) :
    ∃ v, (Binary.parse x).2.eval v :=
  Regular.Output.sound (print x) p

theorem impossible (x : Word) (bad : ¬ ∃ v, (Binary.parse x).2.eval v) :
    ¬ ∃ f, (assembly x).Placed f :=
  fun ⟨_,p⟩ => bad (sound x p)

local instance inhabitants (x : Word) : Nonempty (Plates x) :=
  ⟨.inl (Printer.reaches x).choose⟩

theorem surface (x : Word)
    {P : (assembly x).pins.Ancestry} {C : (assembly x).Flag → P2}
    {w : Plates x → ℝ}
    (fit : (assembly x).Scaled (real2 ∘ C)) (proto : Prototype P C w) :
    ∃ (S : Instance) (e : Plates x ↪ S.F), S.plated 10 ∧
      Fintype.card S.F + Fintype.card S.N + 6141 ≤
        176010 * ((supply x).n * (2 * (supply x).height + 7)) ∧
      S.preserves e ∧ (S.selection e ↔ ∃ f, (assembly x).Placed f) ∧
      (S.unfolds → ∃ v, (Binary.parse x).2.eval v) ∧
      (((∃ v, (Binary.parse x).2.eval v) → Initial S) →
        ∀ policy, OrdinaryPolicy.Models S policy (∃ v, (Binary.parse x).2.eval v)) :=
  Decor.surface x (print x).seat (print x).width fit proto

end VertexDecision.Universal.Manufacture
