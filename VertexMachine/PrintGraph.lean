import VertexMachine.PrintLinks
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open Board (sum prod Small Given)
open Scan Cap Cap.Plates
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000

namespace Param
variable {A B : Type} {w : A → Word} {u : B → Word}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


open Cap.Outline
attribute [local instance] Scan.diskDE Scan.edgeDE

namespace PinsTime
variable (s : PinsTime w pU pK e a r k)
include s

local notation "ol" => fun x => Scan.outline (a x) (order (k x)) (order_all (k x)) (r x)
local notation "pt" => fun x => Print.tile (a x) (e x)
local notation "pw" => fun x => Print.wall (a x) (e x)
local notation "pc" => fun x => Print.belt (e x)
local notation "ph" => fun x => Print.high (pt x) (pw x)
local notation "tr" => fun x => Print.tri (pc x) (pt x) (pw x)

variable {o : ∀ x, (a x).Tile} {sel : ∀ x, Nonroot (o x) → Fin 3}
    (root : Fast w (fun x => Print.tile (a x) (e x) (o x)))
    (mark : Maps w (fun x (y : Nonroot (o x)) => Print.tile (a x) (e x) y.val)
      (fun _ => key) sel)

local notation "pool" => fun x => roofSet (a x) (order (k x)) (order_all (k x)) (r x)

local notation "dd" => fun x => Print.unit (a x) (sel x) (e x)
local notation "ee" => fun x => Print.edge (a x) (sel x) (e x)
local notation "oo" => fun x => Print.ord (a x) (sel x) (e x)

variable {ord : ∀ x, Ordinary (a x).WallIndex (sel x) → Bool}
    (sideOrder : Maps w (fun x => Print.ord (a x) (sel x) (e x)) (fun _ => Print.bit) ord)
    {G : ∀ x, Links (a x).Tile (Nonroot (o x))}
    (routes : Arcs w (fun x => Print.tile (a x) (e x))
      (fun x (y : Nonroot (o x)) => Print.tile (a x) (e x) y.val) G)

include sideOrder in
theorem arrangeT : Maps w oo tr (fun x => arrangeAt (ol x) (sel x) (ord x)) := by
  constructor
  intro B u j i g h
  exact Print.orderT (s.roofT.call j (fun x => (i x).val) g h) (sideOrder.call j i g h)

include sideOrder routes in
theorem arcsT : Arcs w dd ee
    (fun x => (network (pool x) (ol x) (sel x) (ord x) (G x)).G) := by
  apply attached routes
  · constructor
    intro B u j i g h
    exact right (s.wallT.call j (fun x => some (i x)) g ((Fast.const [true]).cat h))
  · constructor
    intro B u j i g h
    have t := (s.arrangeT sideOrder).call j i g h
    unfold Print.tri Print.high prod at t
    exact right (left t)
  · constructor
    intro B u j i g h
    have t := (s.arrangeT sideOrder).call j i g h
    unfold Print.tri Print.high prod at t
    exact right (left (right t))

include root mark sideOrder routes in
theorem networkT : Print.Net w
    (fun x => network (pool x) (ol x) (sel x) (ord x) (G x)) dd ee := by
  have h := s.arcsT sideOrder routes
  have di (x : A) := Print.unitInj (a x) (sel x) (s.flags.inj x)
  have ei (x : A) := Print.edgeInj (a x) (sel x) (s.flags.inj x)
  have os := s.ordinaryRows root mark
  have nodes := diskRows s.tileRows s.wallRows os
  have edges := diskRows (s.nontiles root) s.wallRows os
  exact ⟨di,ei,Rows.dedup nodes di,Rows.dedup edges ei,
    (Fast.const [false,false,true]).cat s.specialT,h.l.call,h.r.call⟩
end PinsTime
end Param

end
end VertexMachine
