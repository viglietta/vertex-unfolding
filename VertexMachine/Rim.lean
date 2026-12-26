import VertexMachine.Ground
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


theorem socketsT {z : ∀ x, Option (a x).WallIndex} (v : Fast w fun i => wo i (z i)) :
    Rows w (fun x => sockets (pool x) (special (a x)) (z x))
      (fun x => prod Print.bit (prod (wa x) key)) := by
  unfold sockets
  apply Rows.filter (Board.Given.pair boolRows (Board.Given.pair s.wallRows
    (Board.finite (Len.const 3))))
  intro B u j i h t
  have y := s.via j h
  have r1 : Bit u fun x => (i x).1 := left t
  have r2 : Fast u fun x => wa (j x) (i x).2.1 := left (right t)
  have r3 := Board.byPairs (f:=fun x => (i x).2.2) (right (right t))
  have eq := sameT (fun x => Print.wallInj _ (y.flags.inj x)) r2 y.specialT
  let o x : Option (a (j x)).WallIndex :=
    if (i x).1 = true ∧ (i x).2.1 = special (a (j x)) then none else some (i x).2.1
  have f : Fast u fun x => wo (j x) (o x) := by
    refine ((band r1 eq).branch (Fast.const [false]) ((Fast.const [true]).cat r2)).change
      fun x => ?_
    simp only [o,Bool.and_eq_true,decide_eq_true_eq]
    split <;> rfl
  have g := sameT (fun x => Print.optInj (Print.wallInj _ (y.flags.inj x))) f (v.via j h)
  exact (band g (r3.post fun b => [decide (b ≠ 1)])).change fun _ => by simp [o]

variable {o : ∀ x, (a x).Tile} {sel : ∀ x, Nonroot (o x) → Fin 3}
local notation "co" => fun x => Print.core (a x) (sel x) (e x)

theorem rimT {z : ∀ x, Option (a x).WallIndex} (v : Fast w fun i => wo i (z i)) :
    Rows w (fun x => rimWall (pool x) (ol x) (sel x) (nxt x) (fl x) (z x)) co := by
  have p := s.successorT.get v
  have b := s.baseT.get (s.wallT.get v)
  have d := s.baseT.get (s.wallT.get p)
  have l := s.groundT.get v
  have m := s.groundT.get p
  unfold rimWall
  apply Source.append
  · have head := Fast.const (w:=w) [false,false]
    have tail := Fast.const (w:=w) [true]
    exact (head.cat b).pair ((head.cat d).pair ((tail.cat l).pair ((tail.cat m).pair (Fast.const []))))
  apply Rows.map (s.socketsT v)
  intro B u j i h t
  have r1 : Bit u fun x => (i x).1 := left t
  have r2 : Fast u fun x => wa (j x) (i x).2.1 := left (right t)
  have r3 : Fast u fun x => key (i x).2.2 := right (right t)
  have r4 := Print.slotT (t:=fun x => ti (j x)) r2 r1 r3
  exact (Fast.const [false,true]).cat ((left r4).pair ((Fast.const [false,false]).cat (right r4)))

end PinsTime

end Param
end
end VertexMachine
