import VertexMachine.Front
import VertexMachine.PrintOrbit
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

open Cap.Plates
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


theorem numberingT : Maps w (fun x => Print.belt (e x)) (fun _ => key)
    (fun i => numbering (r i)) := by
  constructor
  intro B v j i g p
  have t := s.flags.via j g
  exact (t.forward (i:=fun x => (i x).1) (left p)).add
    (t.count.mul (b:=fun y => (i y).2.val) (right p))

theorem unnumberT : Maps w (fun _ => key) (fun x => Print.belt (e x))
    (fun i => (numbering (r i)).symm) := by
  constructor
  intro B v j i g p
  have l := (s.via j g).beltRows
  have y := Rows.pick l (fun x => Fin.cast (pairs_size _ _).symm (i x)) p
  refine y.change fun x => ?_
  simp [pairs]
  rfl

theorem advanceT : Maps w (fun x => Print.belt (e x)) (fun x => Print.belt (e x))
    (fun i => advance (a i) (order (k i))) := by
  constructor
  intro B v j i g p
  have l : Fast v fun x => e (j x) (i x).1 := left p
  have t := s.hopT.call j _ g l
  have b := Board.byPairs (f:=fun x => (i x).2) (right p)
  apply b (fun d x => Print.belt (e (j x)) (advance (a (j x)) (order (k (j x))) ((i x).1,d)))
  intro d
  rcases phases d with rfl|rfl|rfl|rfl
  · exact l.pair (Fast.const _)
  · exact l.pair (Fast.const _)
  · exact l.pair (Fast.const _)
  · exact t.pair (Fast.const _)

theorem stepsT (h : Len w n) (t : Len w m) :
    Len w fun i => 1500*(Cap.Pins.baseBits (n i) (m i)+Fintype.card (R i)+Fintype.card (U i)+1) :=
  (Len.const 1500).mul ((((Param.baseT h t).add s.flags.count).add s.count).add (Len.const 1))

end PinsTime

end Param
end
end VertexMachine
