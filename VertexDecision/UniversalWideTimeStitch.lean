import VertexDecision.UniversalWideTimePartner

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


section
variable {U K R : Type}

def stripBase [DecidableEq U] [DecidableEq R] [Fintype R] (A : Pins U K R) (_ : List K) :=
  A.strip.base

def stripMate [DecidableEq U] [DecidableEq R] [Fintype R] (A : Pins U K R)
    (es : List K) (_ : ∀ i, i ∈ es) := A.strip.mate

def stripWall [DecidableEq U] [DecidableEq R] [Fintype R] (A : Pins U K R)
    (es : List K) (_ : ∀ i, i ∈ es) := A.strip.wall

variable [DecidableEq U] [DecidableEq R] [Fintype R] (A : Pins U K R) (es : List K)
    (h : ∀ i, i ∈ es)

include h in
theorem stripBase_eq (s : Side A.Tile) : stripBase A es s = A.strip.base s := by
  clear h
  rfl

theorem stripMate_eq (s : Side A.Tile) : stripMate A es h s = A.strip.mate s := rfl

theorem stripWall_eq (s : Option A.WallIndex) : stripWall A es h s = A.strip.wall s := rfl

end

section
variable (s : PinsTime w pU pK e a r k)
include s

theorem stripBaseT : Maps w (fun x => side (a x) (e x)) (fun x => Print.belt (e x))
    (fun x => stripBase (a x) (order (k x))) := by
  constructor
  intro B v j i g t
  have d := s.via j g
  refine (d.startT (stripPointT d t)).change fun x => ?_
  rw [Scan.start_eq]
  rfl

theorem stripMateT : Maps w (fun x => side (a x) (e x)) (fun x => side (a x) (e x))
    (fun x => stripMate (a x) (order (k x)) (order_all (k x))) := by
  constructor
  intro B v j i g t
  exact partnerT (s.via j g) t

theorem stripWallT : Maps w (fun x => Print.opt (Print.wall (a x) (e x)))
    (fun x => side (a x) (e x))
    (fun x => stripWall (a x) (order (k x)) (order_all (k x))) := by
  constructor
  intro B v j i g t
  have p := s.labelT.call j i g t
  exact borderT (s.via j g) (z:=fun x => onBelt (Scan.label (a (j x)) (i x))) p

end

end VertexDecision.Universal.WideTime
