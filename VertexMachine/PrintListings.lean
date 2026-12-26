import VertexMachine.PrintOutline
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


theorem boolRows : Given w (fun _ => Listing.bool) (fun _ => Print.bit) :=
  Fast.const (encodeList ([false,true].map Print.bit))

theorem subRows {X : A → Type} {l : ∀ x, List (X x)} {c : ∀ x, X x → Word}
    {P : ∀ x, X x → Prop} {f : ∀ x, X x → Bool}
    {e : ∀ x i, f x i → P x i} (z : Rows w l c)
    (h : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ x, X (j x)),
      Fast u (fun x => w (j x)) → Fast u (fun x => c (j x) (i x)) →
      Bit u (fun x => f (j x) (i x))) :
    Rows w (fun x => (l x).filterMap (fun i =>
      if a : f x i then some (⟨i,e x i a⟩ : Subtype (P x)) else none)) (fun x y => c x y.val) := by
  refine Fast.change (Rows.filter z h) fun x => ?_
  dsimp only
  congr 1
  induction l x with
  | nil => rfl
  | cons a xs ih =>
    cases eq : f x a <;> simp [eq,ih]

namespace PinsTime
variable (s : PinsTime w pU pK e a r k)
include s

local notation "pool" => fun x => roofSet (a x) (order (k x)) (order_all (k x)) (r x)

theorem tileRows : Given w (fun x => (pool x).tiles) (fun x => Print.tile (a x) (e x)) := by
  apply subRows (c:=fun x => tok (e x)) (f:=fun x => Scan.tile (a x) (order (k x)))
    (pairRows (n:=6) s.flags)
  intro B u j i g q
  have d := s.via j g
  have z := d.hubT q
  have l := sameT d.tokenInj q z
  have r := sameT d.tokenInj (d.forwardT q) z
  refine (band (bneg l) (bneg r)).change fun x => ?_
  simp [Scan.tile,ne_eq]

theorem unlabelT : Maps w (fun x => Print.belt (e x))
    (fun x => Print.opt (Print.wall (a x) (e x))) (fun x => unlabel (a x)) := by
  constructor
  intro B u j i g t
  have v := ((s.back.get s.root).via j g).pair (Fast.const (key (2:Fin 4)))
  refine ((t.eq v).branch (Fast.const [false]) ((Fast.const [true]).cat t)).change fun x => ?_
  have inj := Source.prod_inj (s.flags.inj (j x)) (Source.key_inj (n:=4))
  change (if decide (prod (e (j x)) key (i x) =
    prod (e (j x)) key ((a (j x)).along.symm (a (j x)).root,(2:Fin 4))) then [false] else _) = _
  simp only [unlabel,decide_eq_true_eq,inj.eq_iff]
  split <;> rfl

theorem wallsRows : Rows w (fun x => Scan.walls (a x) (r x))
    (fun x => Print.opt (Print.wall (a x) (e x))) :=
  Rows.map s.beltRows s.unlabelT.call

theorem wallRows : Given w (fun x => (pool x).labels) (fun x => Print.wall (a x) (e x)) := by
  let l (x : A) := Scan.walls (a x) (r x)
  have a' : Given w (fun x => (⟨l x,walls_all (a x) (r x)⟩ :
      Listing (Option (a x).WallIndex))) (fun x => Print.opt (Print.wall (a x) (e x))) := s.wallsRows
  apply Board.givenFilterMap (f:=fun _ => id) a'
  intro B u j i g t
  refine (t.sign.branch (t.tail.pair (Fast.const [])) (Fast.const [])).change fun x => ?_
  cases i x <;> rfl

theorem bottomRows : Rows w (fun x => bottoms (a x) (order (k x)) (order_all (k x)) (r x))
    (fun x => Print.bottom (a x) (e x)) := by
  apply subRows (c:=e) (f:=fun x => free (a x) (order (k x))) s.flags.rows
  intro B u j i g q
  have d := s.via j g
  apply bneg
  apply Rows.any d.arms.rows
  intro C v h t r b
  exact sameT (fun y => d.flags.inj (h y)) (d.last.call h t r b) (q.via h r)

theorem rawRows : Given w (fun x => (pool x).raw)
    (fun x => Print.raw (Print.tile (a x) (e x)) (Print.wall (a x) (e x))) := by
  have z := Board.finite (w:=w) (Len.const 3)
  have m := z.pair s.tileRows
  exact m.alt (m.alt (z.pair (boolRows.pair s.wallRows)))

variable {o : ∀ x, (a x).Tile} {sel : ∀ x, Nonroot (o x) → Fin 3}
    (root : Fast w (fun x => Print.tile (a x) (e x) (o x)))
    (mark : Maps w (fun x (y : Nonroot (o x)) => Print.tile (a x) (e x) y.val)
      (fun _ => key) sel)

include root in
theorem nontiles : Given w (fun x => (pool x).tiles.filter (fun t => t ≠ o x))
    (fun x y => Print.tile (a x) (e x) y.val) := by
  apply Board.givenFilterMap s.tileRows
  intro B u j i g h
  have t := sameT (fun x => Print.tileInj (a (j x)) (s.flags.inj _)) h (root.via j g)
  refine (t.branch (Fast.const []) (h.pair (Fast.const []))).change fun x => ?_
  by_cases z : i x = o (j x) <;> simp [z,Board.emitIf]

include root in
theorem joins : Given w (fun x => (pool x).joins (o x))
    (fun x => sum (fun y : Nonroot (o x) => Print.tile (a x) (e x) y.val)
      (Print.wall (a x) (e x))) :=
  (s.nontiles root).alt s.wallRows

omit s [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] in
theorem chosenT {v : ∀ x, Join (o x) (a x).WallIndex}
    (h : Maps w (fun x (y : Nonroot (o x)) => Print.tile (a x) (e x) y.val)
      (fun _ => key) sel)
    (z : Fast w (fun x => sum (fun y : Nonroot (o x) => Print.tile (a x) (e x) y.val)
      (Print.wall (a x) (e x)) (v x))) :
    Fast w fun x => Print.raw (Print.tile (a x) (e x)) (Print.wall (a x) (e x))
      (chosen (sel x) (v x)) := by
  apply bySum (f:=fun x l => Print.raw (Print.tile (a x) (e x)) (Print.wall (a x) (e x))
      (chosen (sel x) l)) z
  · exact fun j i g q => (Fast.const [true,false]).cat ((h.call j i g q).pair q)
  · exact fun _ _ _ q => (Fast.const [true,true]).cat
      ((Fast.const (key (0:Fin 3))).pair ((Fast.const [false]).pair q))

include root mark in
theorem ordinaryRows : Given w (fun x => (pool x).ordinary (sel x))
    (fun x => Print.ord (a x) (sel x) (e x)) := by
  apply subRows (f:=fun x => (pool x).regular (sel x)) s.rawRows
  intro B u j i g t
  apply bneg
  apply Rows.any (Rows.via (s.joins root) j g)
  intro C v l y b q
  have d := chosenT ((mark.via j g).via l b) q
  have inj (x : A) : Function.Injective
      (Print.raw (Print.tile (a x) (e x)) (Print.wall (a x) (e x))) :=
    Source.sum_inj (Source.prod_inj Source.key_inj (Print.tileInj _ (s.flags.inj _)))
      (Source.sum_inj (Source.prod_inj Source.key_inj (Print.tileInj _ (s.flags.inj _)))
        (Source.prod_inj Source.key_inj (Source.prod_inj Print.bitInj
          (Print.wallInj _ (s.flags.inj _)))))
  exact sameT (fun x => inj (j (l x))) d (t.via l b)
end PinsTime
end Param

end
end VertexMachine
