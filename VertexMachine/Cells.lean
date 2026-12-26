import VertexMachine.Rim
import VertexMachine.CellsPatch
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


variable {o : ∀ x, (a x).Tile} {sel : ∀ x, Nonroot (o x) → Fin 3}
  {ord : ∀ x, Ordinary (a x).WallIndex (sel x) → Bool}
  (mark : Maps w (fun x (y : Nonroot (o x)) => Print.tile (a x) (e x) y.val) (fun _ => key) sel)
  (val : Maps w (fun x => Print.ord (a x) (sel x) (e x)) (fun _ => Print.bit) ord)
include mark val
attribute [local instance] Scan.diskDE Scan.edgeDE
local notation "co" => fun x => Print.core (a x) (sel x) (e x)
local notation "cd" => fun x => codeName (a x) (sel x) (e x) (pU x)
local notation "pcs" => fun x => pieceName (a x) (sel x) (e x)
local notation "rows" => fun x => cornersAt (pool x) (ol x) (sel x) (ord x) (nxt x) (fl x)
  (lowRow (a x) (order (k x)) (order_all (k x)) (r x))
local notation "encodedRow" => fun x l => encodeList (List.map (co x) l)

theorem cornersT {z : ∀ x, Code (U x) (a x).WallIndex (sel x)}
    (h : Fast w fun x => cd x (z x)) :
    Rows w (fun x => rows x (z x)) co := by
  apply bySum (c:=pU) (d:=fun x => sum (wo x) (pcs x)) (i:=z)
    (f:=fun x y => encodedRow x (rows x y)) h
  · intro B u j i g p
    have l := (s.via j g).lowRowT p
    exact Rows.map (d:=fun x => co (j x)) (f:=fun _ => Sum.inr)
      l (fun _ _ _ t => (Fast.const [true]).cat t)
  intro B u j i g p
  apply bySum (i:=i) (c:=fun x => wo (j x)) (d:=fun x => pcs (j x))
    (f:=fun x y => encodedRow (j x) (rows (j x) (.inr y))) p
  · intro D v l y u1 t
    exact (s.via (fun x => j (l x)) (g.via l u1)).rimT (sel:=fun x => sel (j (l x))) t
  intro D v l y u1 t
  let j1 x := j (l x)
  have v1 := g.via l u1
  have r1 := (s.via j1 v1).patchT (mark.via j1 v1) (val.via j1 v1)
  have r2 : Rows v (fun x => patchCorners (ol (j1 x)) (sel (j1 x)) (ord (j1 x)) (y x))
      (fun x => Print.vertex (a (j1 x)) (sel (j1 x)) (e (j1 x))) := r1.get t
  exact Rows.map (d:=fun x => co (j1 x)) (f:=fun _ => Sum.inl)
    r2 (fun _ _ _ p1 => (Fast.const [false]).cat p1)

theorem cellsT : Maps w (fun x => Print.face (a x) (sel x) (e x) (pU x)) encodedRow
    (fun x => cells (a x) (order (k x)) (order_all (k x)) (r x) (sel x) (ord x)) := by
  constructor
  intro B u j i h t
  have y := (s.coreCodeT (sel:=sel)).call j i h t
  have b := (s.via j h).cornersT (mark.via j h) (val.via j h) y
  exact Rows.dedup b (fun x => Print.coreInj _ _ (s.flags.inj _))

end PinsTime

end Param
end
end VertexMachine
