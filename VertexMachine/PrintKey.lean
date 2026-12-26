import VertexMachine.PrintListings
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

namespace Print

def old {T P : Type} (t : T → Word) (p : P → Word) : Old T P → Word :=
  sum (sum t p) p
def high {T P : Type} (t : T → Word) (p : P → Word) : High T P → Word :=
  prod key (old t p)
def tri {V T P : Type} (v : V → Word) (t : T → Word) (p : P → Word) (r : Triangle V T P) :=
  pairWords (high t p r.a) (pairWords (high t p r.b) (sum v (high t p) r.c))

variable {A : Type} {w : A → Word} {V T P : A → Type}
    {v : ∀ i, V i → Word} {t : ∀ i, T i → Word} {p : ∀ i, P i → Word}

theorem turnT {s : ∀ x, Side (T x)} (h : Fast w fun x => prod key (t x) (s x)) :
    Fast w fun x => prod key (t x) (Cap.turn (s x)) := by
  unfold prod at h
  exact ((Board.byPairs (left h)).post (fun i => key (i+1))).pair (right h)

theorem prevT {s : ∀ x, Side (T x)} (h : Fast w fun x => prod key (t x) (s x)) :
    Fast w fun x => prod key (t x) (Cap.prev (s x)) := by
  unfold prod at h
  exact ((Board.byPairs (left h)).post (fun i => key (i+2))).pair (right h)

theorem hubT {s : ∀ x, Side (T x)} (h : Fast w fun x => prod key (t x) (s x)) :
    Fast w fun x => high (t x) (p x) (Cap.hub (s x)) := by
  unfold prod at h
  exact (left h).pair ((Fast.const [false,false]).cat (right h))

theorem slotT {x : ∀ i, P i} {b : A → Bool} {i : A → Fin 3} (h : Fast w fun y => p y (x y))
    (q : Bit w b) (k : Fast w fun y => key (i y)) :
    Fast w fun y => high (t y) (p y) (slot (b y) (x y) (i y)) := by
  refine (k.pair (q.branch ((Fast.const [true]).cat h)
    ((Fast.const [false,true]).cat h))).change fun y => ?_
  cases b y <;> rfl

theorem orderT {r : ∀ x, Triangle (V x) (T x) (P x)} {b : A → Bool}
    (h : Fast w fun x => tri (v x) (t x) (p x) (r x)) (q : Bit w b) :
    Fast w fun x => tri (v x) (t x) (p x) ((r x).order (b x)) := by
  unfold tri at h
  refine (q.branch ((left (right h)).pair ((left h).pair (right (right h)))) h).change
    fun x => ?_
  cases b x <;> rfl
end Print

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

theorem keyT {v : ∀ x, (a x).WallIndex} {b : A → Bool} (q : Bit w b)
    (h : Fast w fun x => pw x (v x)) : Fast w fun x => side (a x) (e x) ((ol x).key (b x) (v x)) := by
  have eq := sameT (fun x => Print.wallInj _ (s.flags.inj x)) h s.specialT
  apply s.wallT.get (x:=fun x => if b x = true ∧ v x = special (a x) then none else some (v x))
  refine ((band q eq).branch (Fast.const [false]) ((Fast.const [true]).cat h)).change fun x => ?_
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split <;> rfl

theorem shaftT {v : ∀ x, (a x).WallIndex} {b : A → Bool} (q : Bit w b)
    (h : Fast w fun x => pw x (v x)) : Fast w fun x => pc x ((ol x).shaft (b x) (v x)) := by
  have y := s.keyT q h
  apply s.baseT.get
    (x:=fun x => if b x then turn ((ol x).key (b x) (v x)) else (ol x).key (b x) (v x))
  refine (q.branch (Print.turnT y) y).change fun x => ?_
  cases b x <;> rfl

theorem exitT {v : ∀ x, Option (a x).WallIndex}
    (h : Fast w fun x => Print.opt (pw x) (v x)) :
    Fast w fun x => tr x ((ol x).exit (v x)) := by
  have y := s.wallT.get h
  have g := s.baseT.get (Print.turnT y)
  let last (x : A) (i : Option (a x).WallIndex) :=
    i.elim (true,special (a x)) (fun y => (decide (y ≠ special (a x)),y))
  let z (x : A) := last x (v x)
  have p : Fast w fun x => prod Print.bit (pw x) (z x) := by
    apply Print.optCase (f:=fun x i => prod Print.bit (pw x) (last x i)) h
    · exact (Fast.const [true]).pair s.specialT
    · intro B u j i g q
      have eq := sameT (fun x => Print.wallInj _ (s.flags.inj _)) q (s.specialT.via j g)
      have a1 : Bit u (fun x => decide (i x ≠ special (a (j x)))) :=
        (bneg eq).change fun _ => by simp
      exact a1.pair q
  unfold prod Print.bit at p
  have pt1 := Print.slotT (t:=pt) (right p) (left p) (i:=fun _ => 2) (Fast.const _)
  refine ((Print.hubT (p:=pw) y).pair (pt1.pair ((Fast.const [false]).cat g))).change fun x => ?_
  unfold z last
  cases v x <;> rfl
end PinsTime
end Param

end
end VertexMachine
