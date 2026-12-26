import Blooming.SearchMap
import Blooming.SearchClocks

namespace Bloom.Search.Binary.Gen
open Complexity Bridge ConvexUnfolding
open SectionI.Reg (rep unaryClampW_polyTime unaryClampW_spec)
open SectionF.RegisteredIteration
variable {A : Type} {w f : A → Word} {n : A → Nat}

theorem tally (v : Word) :
    ((List.finRange v.length).flatMap fun j =>
       if v.take (j.val+1) = rep (j.val+1) then [true] else []) = rep (count v) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [List.length_cons,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    cases b
    · simp [rep,List.replicate_succ,count,List.flatMap_eq_nil_iff]
    simp only [List.take_succ_cons,Fin.val_succ,Fin.val_zero,rep,List.replicate_succ,
      List.cons.injEq,true_and,List.take_zero,List.replicate_zero,ite_true,List.singleton_append,
      count]
    exact ih

theorem Fast.tally (h : Fast w f) : Len w (fun x => count (f x)) := by
  have a := h.len
  have j := (idx w (fun x => (f x).length)).add (Len.const 1)
  apply Fast.change (loop a ((((h.lift _).take j).eq j).branch (Fast.const [true]) (Fast.const [])))
  intro x
  simp only [decide_eq_true_eq]
  exact Gen.tally (f x)

theorem Fast.numTail (h : Fast w f) : Fast w (fun x => (number (f x)).2) :=
  (h.drop (h.tally.add (Len.const 1))).drop h.tally

def bits (v : Word) := (v.drop (count v+1)).take (count v)
theorem Fast.numBits (h : Fast w f) : Fast w (fun x => bits (f x)) :=
  (h.drop (h.tally.add (Len.const 1))).take h.tally

theorem Fast.capped (h : Fast w f) (l : Len w n) :
    Len w (fun x => min (number (f x)).1 (n x)) := by
  apply Fast.change ((h.numBits.pair l).call unaryClampW_polyTime)
  intro x
  rw [unaryClampW_spec,← GateInit.conv]
  simp [number,bits,rep]

theorem Fast.tail (h : Fast w f) : Fast w (fun x => (f x).tail) :=
  (h.drop (Len.const 1)).change fun x => by cases f x <;> rfl

theorem Fast.after (h : Fast w f) : Fast w (fun x => (scalar (f x)).2) :=
  h.tail.numTail.numTail

theorem after_small (v : Word) : (scalar v).2.length ≤ v.length := by
  simp [scalar,number]

structure Shrink (g : Word → Word) : Prop where
  time : PolyTime g
  size : ∀ v, (g v).length ≤ v.length

theorem Fast.iter {g : Word → Word} (h : Fast w f) (e : Shrink g) (l : Len w n) :
    Fast w (fun x => SectionF.RegisteredIteration.iter g (n x) (f x)) := by
  obtain ⟨p,pp,hp⟩ := h
  obtain ⟨q,pq,hq⟩ := l
  refine ⟨_,iterateWith_polyTime g p q
    (iterateWord_polyTime_of_nonexpanding _ e.time e.size) pp pq, fun x => ?_⟩
  simp [iterateWith,hp,hq,rep]

end Bloom.Search.Binary.Gen
