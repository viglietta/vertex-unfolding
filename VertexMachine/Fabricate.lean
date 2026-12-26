import VertexMachine.Cells
import VertexMachine.PrintTerminal
import VertexMachine.Roof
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

set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2000000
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

theorem fabricateT {C M : ∀ i, R i → Tilt.P2} {F : ∀ i, U i → Tilt.P2}
    (h : Len w n) (t : Len w m)
    (c : Maps w e (fun _ => xy) C) (d : Maps w e (fun _ => xy) M)
    (f : Maps w pU (fun _ => xy) F) :
    Fast w fun i => Binary.table (fabricate (a i) (r i) (k i) (C i) (M i) (F i) (n i) (m i)) := by
  have y := s.paintedRoofT h t c d f
  have z := s.headT (M:=M) (F:=F) h t c
  have route : Arcs w (fun i => Print.tile (a i) (e i))
      (fun i (j : Nonroot (leader (a i) (r i) (k i))) => Print.tile (a i) (e i) j.val)
      (fun i => routes (a i) (r i) (k i)) :=
    ⟨s.routesT,⟨fun _ _ _ u => u⟩⟩
  exact s.terminalT s.lead s.marksT y.1 route y.2 z.M z.t (inputT h t) (s.cellsT s.marksT y.1)


end PinsTime

end Param
end
end VertexMachine
