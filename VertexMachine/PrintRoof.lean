import VertexMachine.PrintKey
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


namespace PinsTime
variable (s : PinsTime w pU pK e a r k)
include s

local notation "ol" => fun x => Scan.outline (a x) (order (k x)) (order_all (k x)) (r x)
local notation "pt" => fun x => Print.tile (a x) (e x)
local notation "pw" => fun x => Print.wall (a x) (e x)
local notation "pc" => fun x => Print.belt (e x)
local notation "ph" => fun x => Print.high (pt x) (pw x)
local notation "tr" => fun x => Print.tri (pc x) (pt x) (pw x)


theorem jointT {v : ∀ x, Side (a x).Tile}
    (h : Fast w fun x => side (a x) (e x) (v x)) :
    Fast w fun x => tr x ((ol x).joint (v x)) := by
  let hit (x : A) (i : Option (a x).WallIndex) := decide ((ol x).wall i = v x)
  let result (x : A) (i : Option (Option (a x).WallIndex)) :=
    tr x (match i with
      | some y => (ol x).exit y
      | none => ⟨Cap.hub (v x),Cap.hub ((ol x).mate (v x)),.inl ((ol x).base (v x))⟩)
  have m := Print.hubT (p:=pw) (s.mateT.get h)
  have y := (Print.hubT (p:=pw) h).pair (m.pair ((Fast.const [false]).cat (s.baseT.get h)))
  refine (Print.findCode s.wallsRows (out:=result) (p:=hit) ?_ y
    (fun j _ g t => (s.via j g).exitT t)).change fun x => ?_
  · intro B u j i g t
    have eq := sameT (fun x => Source.prod_inj Source.key_inj
      (Print.tileInj (a (j x)) (s.flags.inj _))) (s.wallT.call j i g t) (h.via j g)
    exact eq
  · simp only [result,hit,Patch.Select.InputKey.joint,outline]
    split <;> split <;> grind

theorem notchT {v : ∀ x, (a x).WallIndex} {b : A → Bool} (q : Bit w b)
    (h : Fast w fun x => pw x (v x)) (i : Fin 3) :
    Fast w fun x => tr x ((ol x).notch i (b x) (v x)) := by
  have y := s.keyT q h
  have m := Print.hubT (p:=pw) y
  have g := (Fast.const [true]).cat m
  have w1 (j : Fin 3) := Print.slotT (t:=pt) h q (i:=fun _ => j) (Fast.const _)
  fin_cases i
  · have eq := sameT (fun x => Print.wallInj _ (s.flags.inj x)) h s.specialT
    have r := Print.slotT (t:=pt) h (b:=fun _ => false) (Fast.const [false])
      (i:=fun _ => 2) (Fast.const _)
    have z := Print.slotT (t:=pt) h (b:=fun _ => true) (Fast.const [true])
      (i:=fun _ => 0) (Fast.const _)
    refine ((band q (bneg eq)).branch (r.pair (z.pair g))
      (m.pair ((w1 0).pair ((Fast.const [false]).cat (s.baseT.get y))))).change fun x => ?_
    simp only [Patch.Select.InputKey.notch,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_false_iff_not,ne_eq,outline]
    split
    · rename_i h
      simp only [h]
      rfl
    · rename_i h
      simp only [h,ite_false]
      rfl
  · exact (w1 0).pair ((w1 1).pair g)
  · exact (w1 1).pair ((w1 2).pair g)

theorem roofT : Maps w (fun x => Print.raw (pt x) (pw x)) tr
    (fun x => (ol x).roof) := by
  constructor
  intro B u j i g h
  have d := s.via j g
  apply bySum (f:=fun x v => tr (j x) ((ol (j x)).roof v)) h
  · intro C v k i b q
    have t := (d.via k b).baseT.get q
    exact (Print.hubT (p:=fun x => pw (j (k x))) (Print.prevT q)).pair
      ((Print.hubT (p:=fun x => pw (j (k x))) q).pair ((Fast.const [false]).cat t))
  · intro C v k i b q
    apply bySum (f:=fun x y => tr (j (k x)) ((ol (j (k x))).roof (.inr y))) q
    · intro D z l y m p
      exact ((d.via k b).via l m).jointT p
    · intro D z l y m p
      unfold prod Print.bit at p
      have t := ((d.via k b).via l m).notchT (left (right p)) (right (right p))
      exact Board.byPairs (left p) (fun r x => tr (j (k (l x)))
        ((ol (j (k (l x)))).notch r (y x).2.1 (y x).2.2)) t
end PinsTime
end Param

end
end VertexMachine
