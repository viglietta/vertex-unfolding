import VertexMachine.Names
import VertexMachine.Bound
import VertexMachine.PrintChoice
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

open Scan

variable {V C : A → Type} [∀ x, DecidableEq (V x)] {e : ∀ x, V x → Word}
   {g : ∀ x, C x → Word} {edges : ∀ x, State (V x) (C x)} {r y : ∀ x, V x}

theorem sameT (inj : ∀ x, Function.Injective (e x)) (a : Fast w fun x => e x (r x))
    (b : Fast w fun x => e x (y x)) : Bit w fun x => decide (r x = y x) :=
  (a.eq b).change fun x => by simp [(inj x).eq_iff]

def edge {X Y : Type} (a : X → Word) (b : Y → Word) (v : Arc X Y) :=
  pairWords (a v.src) (pairWords (a v.dst) (b v.tag))

theorem visitedT (inj : ∀ x, Function.Injective (e x)) (a : Fast w fun x => e x (r x))
    (l : Rows w edges fun x => edge (e x) (g x))
    (b : Fast w fun x => e x (y x)) : Bit w fun x => visited (r x) (edges x) (y x) := by
  apply bor (sameT inj b a)
  apply Rows.any l
  intro B v j i h p
  exact sameT (fun z => inj (j z)) (left (right p)) (b.via j h)

theorem edgeLimit {X : Type} (xs : List X) (c : X → Word)
    {x : X} (h : x ∈ xs) : 2*(c x).length+1 ≤ (encodeList (xs.map c)).length := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons,encodeList,pairWords_length]
    rcases List.mem_cons.mp h with rfl|t
    · omega
    · have := ih t; omega

theorem searchLimit {X Y : Type} [DecidableEq X] (a : X) (es : State X Y)
    (c : Arc X Y → Word) (t : ℕ) :
    (encodeList ((search a es t).map c)).length ≤ (encodeList (es.map c)).length*t := by
  induction t with
  | zero => simp [search,encodeList]
  | succ t ih =>
    rw [search,Nat.mul_succ]
    dsimp only
    split
    · omega
    next i h =>
      have e := edgeLimit es c (List.mem_of_find?_eq_some h)
      rw [List.map_cons,encodeList,pairWords_length]
      omega

theorem searchT (inj : ∀ x, Function.Injective (e x)) (a : Fast w fun x => e x (r x))
    (l : Rows w edges fun x => edge (e x) (g x)) (t : Len w n) :
    Rows w (fun x => search (r x) (edges x) (n x)) fun x => edge (e x) (g x) := by
  let c x := edge (e x) (g x)
  let z x i := encodeList ((search (r x) (edges x) i).map (c x))
  apply iterateFor (value:=z) t (l.len.mul t) (Fast.const [])
  · intro i k h
    simp only [rep,List.length_replicate]
    exact (searchLimit _ _ _ _).trans (Nat.mul_le_mul_left _ h)
  intro B v j k _ s old
  let st (i : B) := search (r (j i)) (edges (j i)) (k i)
  have list : Rows v st (fun i => c (j i)) := old
  let emit i (d : Option (Arc (V (j i)) (C (j i)))) := match d with
    | none => z (j i) (k i)
    | some b => pairWords (c (j i) b) (z (j i) (k i))
  refine (Print.findCode (Rows.via l j s) (out:=emit)
    (p:=fun i => usable (r (j i)) (st i)) ?_ old
    (fun p _ u f => f.pair (old.via p u))).change fun i => ?_
  · intro D w p b u f
    have v := Rows.via list p u
    have h := (a.via j s).via p u
    exact band (visitedT (fun t => inj (j (p t))) h v (left f))
      (bneg (visitedT (fun t => inj (j (p t))) h v (left (right f))))
  · dsimp only [emit,z,st]
    rw [search]
    dsimp only
    split <;> rename_i h <;> rw [h] <;> rfl

def pickArc {X Y : Type} (a : X) (b : Y) : Option (Arc X Y) → X × Y
  | none => (a,b)
  | some i => (i.src,i.tag)

theorem read_pick {X Y : Type} [DecidableEq X] (a : X) (b : Y) (l : State X Y) (v : X) :
    (Scan.read a b l v).2 = pickArc a b (l.find? (fun f => decide (f.dst = v))) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    by_cases t : f.dst = v <;> simp [Scan.read,List.find?,t,ih,pickArc]

theorem recordT {z : ∀ i, C i} (inj : ∀ x, Function.Injective (e x))
    (a : Fast w fun x => e x (r x)) (b : Fast w fun x => g x (z x))
    (l : Rows w edges fun x => edge (e x) (g x)) (t : Len w n)
    (v : Fast w fun x => e x (y x)) :
    Fast w fun x => Board.prod (e x) (g x) (record (r x) (z x) (edges x) (n x) (y x)).2 := by
  simp only [record,read_pick]
  apply Print.findCode (searchT inj a l t)
    (out:=fun i o => Board.prod (e i) (g i) (pickArc (r i) (z i) o))
    (p:=fun i f => decide (f.dst = y i)) _ (a.pair b)
  · intro B u j f h p
    exact (left p).pair (right (right p))
  · intro B u j f h p
    exact sameT (fun i => inj (j i)) (left (right p)) (v.via j h)


end Param
end
end VertexMachine
