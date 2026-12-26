import VertexMachine.PrintRoof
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


section
variable {V E C D P : A → Type}
  {v : ∀ x, V x → Word} {m : ∀ x, E x → Word} {c : ∀ x, C x → Word} {d : ∀ x, D x → Word}
  {p : ∀ x, P x → Word} {G : ∀ x, Links (V x) (E x)}

structure Arcs (w : A → Word) {V E : A → Type} (v : ∀ x, V x → Word) (m : ∀ x, E x → Word)
    (G : ∀ x, Links (V x) (E x)) : Prop where
  l : Maps w m v (fun x => (G x).left)
  r : Maps w m v (fun x => (G x).right)

theorem Arcs.attach (h : Arcs w v m G) {f : ∀ x, C x → V x} (t : Maps w c v f) :
    Arcs w (fun x => sum (v x) (c x)) (fun x => sum (m x) (c x))
      (fun x => (G x).attach (f x)) := by
  constructor
  · constructor
    intro B u j i g q
    have f' := h.l.via j g
    have t' := t.via j g
    apply bySum (f:=fun x a => sum (v (j x)) (c (j x))
      (((G (j x)).attach (f (j x))).left a)) q
    · exact fun b y z r => (Fast.const [false]).cat (f'.call b y z r)
    · exact fun b y z r => (Fast.const [false]).cat (t'.call b y z r)
  · constructor
    intro B u j i g q
    have f' := h.r.via j g
    apply bySum (f:=fun x a => sum (v (j x)) (c (j x))
      (((G (j x)).attach (f (j x))).right a)) q
    · exact fun b y z r => (Fast.const [false]).cat (f'.call b y z r)
    · exact fun _ _ _ r => (Fast.const [true]).cat r

theorem Maps.alt {f : ∀ x, C x → V x} {g : ∀ x, D x → V x} (s : Maps w c v f) (t : Maps w d v g) :
    Maps w (fun x => sum (c x) (d x)) v (fun x => Sum.elim (f x) (g x)) := by
  constructor
  intro B u j i b q
  apply bySum (f:=fun x y => v (j x) (Sum.elim (f (j x)) (g (j x)) y)) q
  · exact (s.via j b).call
  · exact (t.via j b).call

theorem attached {o : ∀ x, V x} {H : ∀ x, Links (V x) (Nonroot (o x))}
    (h : Arcs w v (fun x y => v x y.val) H)
    {pick : ∀ x, P x → V x} (t : Maps w p v pick)
    {left right : ∀ x, C x → Old (V x) (P x)}
    (l : Maps w c (fun x => Print.old (v x) (p x)) left)
    (r : Maps w c (fun x => Print.old (v x) (p x)) right) :
    Arcs w (fun x => Print.disk (v x) (p x) (c x))
      (fun x => Print.disk (fun y : Nonroot (o x) => v x y.val) (p x) (c x))
      (fun x => net (H x) (pick x) (left x) (right x)) := by
  have q : Maps w p (fun x => sum (v x) (p x)) (fun _ => Sum.inr) :=
    ⟨fun _ _ _ z => (Fast.const [true]).cat z⟩
  have a := ((h.attach t).attach q).attach (l.alt (l.alt r))
  apply a.attach
  have u : Maps w c (fun x => sum (Print.old (v x) (p x)) (sum (c x) (sum (c x) (c x))))
      (fun _ y => Sum.inr (.inr (.inl y))) :=
    ⟨fun _ _ _ z => (Fast.const [true,true,false]).cat z⟩
  have z : Maps w c (fun x => sum (Print.old (v x) (p x)) (sum (c x) (sum (c x) (c x))))
      (fun _ y => Sum.inr (.inr (.inr y))) :=
    ⟨fun _ _ _ z => (Fast.const [true,true,true]).cat z⟩
  exact u.alt z

theorem diskRows {ts : ∀ x, Listing (V x)} {ps : ∀ x, Listing (P x)}
    {cs : ∀ x, Listing (C x)} (s : Given w ts v) (t : Given w ps p) (u : Given w cs c) :
    Given w (fun x => Listing.disks (ts x) (ps x) (cs x))
      (fun x => Print.disk (v x) (p x) (c x)) :=
  (((s.alt t).alt t).alt (u.alt (u.alt u))).alt (u.alt u)

theorem optionRows {ts : ∀ x, Listing (V x)} (s : Given w ts v) :
    Given w (fun x => (ts x).asOption) (fun x => Print.opt (v x)) := by
  apply Source.push (i:=fun _ => none) (Fast.const [false])
  apply Rows.map s
  exact fun _ _ _ z => (Fast.const [true]).cat z
end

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

include root mark

theorem verticesT : Given w
    (fun x => coreVertices (a x) (order (k x)) (order_all (k x)) (r x) (sel x))
    (fun x => Print.core (a x) (sel x) (e x)) := by
  apply Given.alt _ s.bottomRows
  apply Given.alt s.beltRows
  exact (Board.finite (Len.const 3)).pair (diskRows s.tileRows s.wallRows (s.ordinaryRows root mark))

theorem baseRowsT : Given w
    (fun x => baseRows (a x) (order (k x)) (order_all (k x)) (r x) (sel x))
    (fun x => Print.face (a x) (sel x) (e x) (pU x)) := by
  have top : Given w (fun x => owners (a x) (r x)) pU :=
    Rows.map s.flags.rows s.own.call
  exact top.alt (optionRows (diskRows (s.nontiles root) s.wallRows (s.ordinaryRows root mark)))
end PinsTime
end Param

end
end VertexMachine
