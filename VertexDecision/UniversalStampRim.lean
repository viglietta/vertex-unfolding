import VertexDecision.UniversalStampRead

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Stamp
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open VertexDecision.Universal.Lattice.Time (Point neg)
open VertexMachine.Board (Small)
open Param (constant negQ)
variable {A B : Type} {w : A → Word} {v : B → Word}
   {xs : A → List XY} {s : A → Bool} {L : A → ℚ} {x : A → XY}


theorem coordT (p : Pt) (s : Bool) (l : Qval w L) {z : A → P2} (a : ReadPoint w z) :
    ReadPoint w (fun i => coord 0 p s (L i) (z i)) := by
  have f := divQ (constant 1) (mulQ (constant 10) l)
  have x := constant (w:=w) ((p-0).1:ℚ)
  have y := constant (w:=w) ((p-0).2:ℚ)
  have b : Qval w fun i => (z i).1 := left a
  have c : Qval w fun i => (z i).2 := right a
  cases s
  · exact (mulQ f (subQ (mulQ (negQ b) y) (mulQ c x))).pair
      (mulQ f (subQ (mulQ b x) (mulQ c y)))
  exact (addQ (constant (((p-0).1:ℚ)/4)) (mulQ f (addQ (mulQ b y) (mulQ c x)))).pair
    (addQ (constant (((p-0).2:ℚ)/4)) (mulQ f (addQ (mulQ (negQ b) x) (mulQ c y))))

theorem rimT (p : Pt) (s : Bool) (l : Qval w L) :
    Fast w fun i => UniversalRun.outline (rim 0 p s (L i)) := by
  have h := fixedT (List.finRange 10).reverse
    (fun i j => coord 0 p s (L i) (Stock.base (L i) j))
    (fun j => coordT p s l (baseT l j))
  exact h.change fun i => by simp only [Fabric.rim,List.map_reverse,List.map_map,Function.comp_def]

theorem outlineT (a : Corners w xs) (b : Bit w s) (l : Qval w L) :
    Fast w fun i => UniversalRun.outline (Stamp.outline (xs i) (s i) (L i)) :=
  ((aimT a).prod (Small.bit b))
    (fun d i => UniversalRun.outline (rim 0 d.1 d.2 (L i))) fun _ => rimT _ _ l

theorem fixedPinT (p : Pt) (s b : Bool) (j : Option Bool) (l : Qval w L) :
    ReadPoint w fun i => Fabric.pin 0 p s (L i) (b,j) :=
  coordT p s l (baseT l (Fabric.rev s (seat (b,j))))

theorem socketT (a : Corners w xs) (b : Bit w s) (l : Qval w L)
    (p : Fast w fun i => pointCode (x i)) (j : Option Bool) :
    ReadPoint w fun i => Stamp.socket (xs i) (s i) (L i) (x i) j :=
  ((aimT a).prod ((Small.bit b).prod (Small.bit (farT a p))))
    (fun d i => xy (Fabric.pin 0 d.1 d.2.1 (L i) (d.2.2,j))) fun _ => fixedPinT _ _ _ j l

end VertexDecision.Universal.Stamp
