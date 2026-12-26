import VertexMachine.Header
import VertexMachine.PrintRoof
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

open Cap Cap.Outline Scan
open Board (prod sum)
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


local notation "pool" => fun i => roofSet (a i) (order (k i)) (order_all (k i)) (r i)
local notation "ol" => fun i => outline (a i) (order (k i)) (order_all (k i)) (r i)
local notation "be" => fun x => Print.belt (e x)
local notation "ti" => fun x => Print.tile (a x) (e x)
local notation "wa" => fun x => Print.wall (a x) (e x)
local notation "bo" => fun x => Print.bottom (a x) (e x)
local notation "wo" => fun x => Print.opt (wa x)
local notation "bt" => fun x => bottom (a x) (order (k x)) (order_all (k x))
local notation "nxt" => fun x => successor (a x) (order (k x))
local notation "fl" => fun x => ground (a x) (order (k x)) (order_all (k x))

theorem bottomT : Maps w e bo bt := by
  constructor
  intro B v j i h t
  let z x y := decide ((a (j x)).pin (.inr y) = i x)
  let out x (o : Option (K (j x))) := o.elim (e (j x) (i x))
    (fun b => e (j x) ((a (j x)).pin (.inl b)))
  have s1 := s.via j h
  have p := Print.findCode s1.arms.rows (p:=z) (out:=out)
    (fun l b u d => sameT (fun y => s1.flags.inj (l y)) (s1.last.call l b u d) (t.via l u))
    t (fun l b u d => s1.first.call l b u d)
  refine p.change fun x => ?_
  simp only [Print.bottom,bottom,z,out]
  split <;> rename_i q <;> simp only [q,Option.elim]

theorem successorT : Maps w wo wo nxt :=
  ⟨fun j i h t => (s.via j h).unlabelT.get
    ((s.via j h).advanceT.get (s.labelT.call j i h t))⟩

theorem groundT : Maps w wo bo fl := by
  constructor
  intro B v j i h t
  have p := s.labelT.call j i h t
  let z x := Scan.label (a (j x)) (i x)
  have l : Fast v fun x => e (j x) (z x).1 := left p
  have q : Bit v fun x => decide ((z x).2 = 0) :=
    (Board.byPairs (f:=fun x => (z x).2) (right p)).post fun b => [decide (b = 0)]
  apply (s.via j h).bottomT.get
    (x:=fun x => if (z x).2 = 0 then (z x).1 else (a (j x)).along (z x).1)
  refine (q.branch l (s.along.call j _ h l)).change fun x => ?_
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem lowRowT {z : ∀ i, U i} (p : Fast w fun i => pU i (z i)) :
    Rows w (fun i => lowRow (a i) (order (k i)) (order_all (k i)) (r i) (z i)) bo := by
  have ts := Rows.filter s.flags.rows (d:=fun i x => decide ((a i).owner x = z i))
    (fun j i h t => sameT (fun x => s.panels (j x)) (s.own.call j i h t) (p.via j h))
  exact Rows.map (f:=bt) ts s.bottomT.call

end PinsTime

end Param
end
end VertexMachine
