import VertexMachine.Marks
import VertexMachine.PaintPlane
import VertexMachine.RateLayout
import VertexMachine.PrintKey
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

open Cap.Plates Cap.Patch.Select
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 500000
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

variable {M : ∀ i, R i → Tilt.P2} {F : ∀ i, U i → Tilt.P2}
    (c : Maps w e (fun _ => xy) M) (f : Maps w pU (fun _ => xy) F)
include c f


local notation "bGrid" => fun i => grid (a i) (order (k i)) (M i) (F i) (numbering (r i))
local notation "gD" => fun i t => gridAt (a i) (order (k i)) (M i) (F i) (numbering (r i)) t
local notation "ol" => fun i => outline (a i) (order (k i)) (order_all (k i)) (r i)
local notation "be" => fun x => Print.belt (e x)
local notation "ti" => fun x => Print.tile (a x) (e x)
local notation "wa" => fun x => Print.wall (a x) (e x)

theorem speeds (h : Len w n) (b : Qval w p) (t : Qval w q) :
    Maps w be (fun _ => ratWord)
      (fun i => (bGrid i).speeds (n i) (Fintype.card (R i)) (p i) (q i)) :=
  speedsT (g:=bGrid) h ((Len.const 4).mul s.flags.count) s.flags.count b t (s.lowT c f h b)
    (fun j y => (s.via j y).sitesT (c.via j y) (f.via j y) (constant 0))
    s.advanceT s.numberingT s.unnumberT

variable {δ : A → ℚ}
theorem wallValue (h : Len w n) (b : Qval w p) (t : Qval w q) (d : Qval w δ)
    {v : ∀ x, Belt (R x)} (u : Fast w fun x => be x (v x)) :
    Fast w fun i => Paint.wall ((bGrid i).wall (gD i (δ i)) (n i) (p i) (q i) (v i)) := by
  have z := s.shiftedT c f h b d
  have y := s.sitesT c f d
  have l : Fast w fun i => e i (v i).1 := left u
  have j : Bit w fun i => decide ((v i).2 = 0) :=
    (Board.byPairs (f:=fun i => (v i).2) (right u)).post fun j => [decide (j = 0)]
  have i : Fast w fun i => e i (if (v i).2 = 0 then (v i).1 else (a i).along (v i).1) := by
    refine (j.branch l (s.along.get l)).change fun x => ?_
    simp only [decide_eq_true_eq]
    split <;> rfl
  exact Paint.wallAtT (xyT (z.get u)) (xyT (z.get (s.advanceT.get u)))
    (y.site i) b (y.z i) ((s.speeds c f h b t).get u)

theorem headerT (h : Len w n) (b : Qval w p) (t : Qval w q) (d : Qval w δ)
    {z ν l y : A → ℚ} (z1 : Qval w z) (ν1 : Qval w ν) (l1 : Qval w l) (y1 : Qval w y) :
    Paint.HeaderTime w be ti wa
      (fun i => (bGrid i).header (gD i (δ i)) (n i) (p i) (q i)
        (z i) (ν i) (l i) (y i) (ol i).base (ol i).key) := by
  refine ⟨?_,?_,?_,b,z1,ν1,l1,y1⟩
  · intro B u j i a1 p1
    exact (s.shiftedT c f h b d).call j i a1 p1
  · intro flag B u j i a1 p1
    have e1 := s.via j a1
    have v := e1.keyT (v:=i) (b:=fun _ => flag) (Fast.const [flag]) p1
    have v1 := e1.baseT.get v
    exact e1.wallValue (c.via j a1) (f.via j a1) (h.via j a1) (b.via j a1)
      (t.via j a1) (d.via j a1) v1
  · intro flag B u j i a1 p1
    exact (s.via j a1).keyT (v:=i) (b:=fun _ => flag) (Fast.const [flag]) p1

end PinsTime

end Param
end
end VertexMachine
