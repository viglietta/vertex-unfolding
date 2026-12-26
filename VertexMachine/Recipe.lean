import VertexMachine.Marks
import VertexMachine.PaintInterface
import VertexMachine.PrintRoof

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open VertexDecision Scan Cap Cap.Patch Cap.Patch.Select Cap.Plates

namespace VertexMachine.Param
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option linter.unusedSectionVars false

variable {A : Type} {w : A → Word}
variable {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
    {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
    {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
    {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}

namespace PinsTime

def joinName {U K R : Type} (a : Pins U K R) (j : a.Tile) (e : R → Word) :=
  Board.sum (fun y : Nonroot j => Print.tile a e y.val) (Print.wall a e)

local notation "pool" => fun x => roofSet (a x) (order (k x)) (order_all (k x)) (r x)
local notation "ol" => fun x => Scan.outline (a x) (order (k x)) (order_all (k x)) (r x)
local notation "pt" => fun x => Print.tile (a x) (e x)
local notation "pw" => fun x => Print.wall (a x) (e x)
local notation "pc" => fun x => Print.belt (e x)
local notation "rootOf" => fun x => leader (a x) (r x) (k x)
local notation "sel" => fun x => marks (a x) (r x) (k x)
local notation "po" => fun x => Print.ord (a x) (sel x) (e x)
local notation "pj" => fun x => joinName (a x) (rootOf x) (e x)

variable (s : PinsTime w pU pK e a r k)
include s

theorem joinInj (x : A) : Function.Injective (pj x) :=
  Source.sum_inj ((Print.tileInj (a x) (s.flags.inj x)).comp Subtype.val_injective)
    (Print.wallInj (a x) (s.flags.inj x))

theorem checkT :
    Rows w (fun x => ((pool x).check (sel x)).unique) (fun x => Paint.check (po x) (pj x)) := by
  have z : Board.Given w (fun x => (pool x).check (sel x))
      (fun x => Paint.check (po x) (pj x)) :=
    Board.Given.alt (Board.Given.pair (Board.finite (Len.const 3))
      (s.ordinaryRows s.lead s.marksT)) (s.joins s.lead)
  exact Rows.dedup z (fun x => Source.sum_inj
    (Source.prod_inj Source.key_inj (Print.ordInj _ _ (s.flags.inj x))) (s.joinInj x))

theorem fixedT : Paint.Lookup w pj
    (fun x i => Paint.tri (pc x) (pt x) (pw x) ((ol x).fixed (sel x) i)) := by
  intro B u j i hw hi
  have t := s.via j hw
  exact t.roofT.get (chosenT t.marksT hi)

theorem recipeT {low : ∀ x, Belt (R x) → Tilt.P2}
    (h : Maps w pc (fun _ => xy) low) :
    Paint.RecipeTime w pc pt pw po
      (fun x => (ol x).recipe (sel x) (low x) (RoofSet.arrange (pool x).tiles)
        (pool x).tiles.unique ((List.finRange _).map (numbering (r x)).symm)
        ((pool x).ordinary (sel x)).unique) := by
  have ti (x : A) : Function.Injective (pt x) := Print.tileInj _ (s.flags.inj x)
  have oi (x : A) : Function.Injective (po x) := Print.ordInj _ _ (s.flags.inj x)
  have ts := Rows.dedup s.tileRows ti
  refine ⟨Rows.size ts,?_,?_,?_,?_,?_,ts,?_,Rows.dedup (s.ordinaryRows s.lead s.marksT) oi,oi⟩
  · intro B u j i hw hi
    exact h.call j i hw hi
  · intro B u j i hw hi
    exact Source.index (Rows.via ts j hw) (fun x => ti (j x)) i hi
  · intro z B u j i hw hi
    exact s.baseT.call j (fun x => (z,i x)) hw ((Fast.const (key z)).pair hi)
  · intro z B u j i hw hi
    exact (s.via j hw).shaftT (Bit.const z) hi
  · intro B u j i hw hi
    exact s.roofT.call j (fun x => (i x).val) hw hi
  · exact s.beltRows

end PinsTime

end
end VertexMachine.Param
