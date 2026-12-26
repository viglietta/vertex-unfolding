import VertexMachine.Signs
import VertexMachine.BoardPins
import VertexMachine.Source
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Param
variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ} {p q : A → ℚ}
open Dyadic

open Tilt Scan
set_option linter.unusedSectionVars false
open Scan Cap
set_option synthInstance.maxSize 16384
variable {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
    {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
    {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
    {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


namespace PinsTime
variable (s : PinsTime w pU pK e a r k)
include s

variable {M : ∀ i, R i → Tilt.P2} (c : Maps w e (fun _ => xy) M)
include c

theorem normalsT (sig : Signs) (b : ℚ) (ps : Print.All w pU) :
    Maps w pU (fun _ => xy) fun i =>
      let t := pathInfo (a i) (a i).root (order (k i))
      normals (a i).owner (M i) sig b ((a i).owner (a i).root)
        (fun y => (t y).2.1) (fun y => (t y).2.2.2) := by
  let t i := pathInfo (a i) (a i).root (order (k i))
  have y : Maps w pU pU (fun i x => (t i x).2.1) :=
    ⟨fun j i h p => left (s.pathT.call j i h p)⟩
  have z : Maps w pU (fun _ => ratWord)
      (fun i x => signed (a i).owner (M i) sig b (t i x).2.2.2) :=
    ⟨fun j i h p => (s.via j h).signedT (c.via j h) sig b
      (right (right (s.pathT.call j i h p)))⟩
  have val := addQ (constant (b+5)) (mulQ (constant 4) (castQ s.flags.count))
  constructor
  intro B u j i h p
  have a := bandsT (ps.via j h) (fun x => s.panels (j x))
    ((s.own.get s.root).via j h) (y.via j h) (z.via j h) (val.via j h) (s.count.via j h) p
  exact a.x.pair (subQ a.y (constant 1))

end PinsTime

open VertexDecision.Array Trace.Build Board
open scoped Classical
variable {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}

theorem spunT (h : EquationTime w Q) (d : Constants) :
    Maps w (fun _ => flagCode) (fun _ => xy) (fun i => (coordinates (Q i) d).2.1) :=
  ⟨fun j i s p => (spinT (xyT ((chartT h d).call j i s p)) d.rotation).code⟩

theorem normalsMachine (h : EquationTime w Q) (d : Constants) :
    Maps w (fun _ => panelCode) (fun _ => xy) (fun i => (coordinates (Q i) d).2.2) := by
  have ps : Print.All w (fun i => panelCode (Q:=Q i)) :=
    ⟨_,panels h,fun _ _ => iff_of_true (Listing.all _ _) (Finset.mem_univ _)⟩
  exact (pinsT h).normalsT (spunT h d) d.signs d.spread ps

theorem coordinatesMachine (d : Constants) :
    let Q := fun x => (Reduction.generate (Binary.parse x).2).equations
    Maps id (fun _ => flagCode) (fun _ => xy) (fun i => (coordinates (Q i) d).1) ∧
    Maps id (fun _ => flagCode) (fun _ => xy) (fun i => (coordinates (Q i) d).2.1) ∧
    Maps id (fun _ => panelCode) (fun _ => xy) (fun i => (coordinates (Q i) d).2.2) :=
  ⟨chartT Source.generateT d,spunT Source.generateT d,normalsMachine Source.generateT d⟩


end Param
end
end VertexMachine
