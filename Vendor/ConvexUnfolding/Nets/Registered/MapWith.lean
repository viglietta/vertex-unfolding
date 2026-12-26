module

public import ConvexUnfolding.Nets.Registered.Gamma
public import ConvexUnfolding.Machines.RegisteredListFold
public import Complexity.Clock

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered map over an encoded list with a shared context and polynomial output

Module `ConvexUnfolding.Nets.Registered.MapWith`.

`RegisteredListFold.foldWord` needs an accumulator that grows *linearly* in each element,
so it cannot apply a transducer whose output is polynomial in a shared context (for example
exact evaluation of a fixed circuit at the parameter `u = 4^-k` for every facet). This module
gives the missing registered map:

`mapWith g (pairWords ctx (encodeList xs)) = encodeList (xs.map (fun x => g (pairWords ctx x)))`.

Proved: `mapWith_spec`, and `mapWith_polyTime : PolyTime g → PolyTime (mapWith g)` on **every**
input. The size argument: the context and the remaining list never grow (`pairShape`), and each
round adds at most `2·P(2J+1)+3` cells, where `P` is the polynomial output bound of `g`
(`Complexity.polyTime_output_length`) and `J ≤ |input|`; so `iterateWord_polyTime` applies with
`S L = L + L·(2·P(2L+1)+3)`. The output is then reversed by a linear `foldWord`
(`revListW_spec`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold

/-! ## Reversal of an encoded list -/

/-- Cons every element of `ys` in turn onto the encoded list `out`. -/
def revOnto (ys : List W) (out : W) : W := ys.foldl (fun o y => pairWords y o) out

theorem revOnto_encodeList (ys zs : List W) :
    revOnto ys (encodeList zs)=encodeList (ys.reverse++zs) := by
  induction ys generalizing zs with
  | nil => rfl
  | cons y ys ih =>
    show revOnto ys (pairWords y (encodeList zs))=_
    rw [show pairWords y (encodeList zs)=encodeList (y::zs) from rfl,ih]
    simp

/-- `revListW (encodeList ys) = encodeList ys.reverse`. -/
def revListW (w : W) : W :=
  foldWord (pairWith secondWord firstWord) (pairWith (constWord []) (fun w => w) w)

theorem revListW_spec (ys : List W) : revListW (encodeList ys)=encodeList ys.reverse := by
  simp only [revListW,pairWith,constWord,foldWord_spec,firstWord_pair,secondWord_pair]
  have h := revOnto_encodeList ys []
  simp only [List.append_nil] at h
  exact h

theorem revListW_polyTime : PolyTime revListW := by
  have hf := foldWord_polyTime (pairWith secondWord firstWord)
    (pairWith_polyTime _ _ secondWord_polyTime firstWord_polyTime) 2 1 (fun acc x => by
      simp only [pairWith,firstWord_pair,secondWord_pair]
      simp [pairWords]; omega)
  exact polyTime_comp (g:=foldWord _) hf (pairWith_polyTime _ _ (constWord_polyTime []) polyTime_id)

/-! ## The map step -/

/-- State `pairWords ctx (pairWords rest out)`: apply `g` to `(ctx, head rest)`, cons the
result onto `out`, drop the head of `rest`. -/
def mapBuild (g : W → W) : W → W :=
  pairWith firstWord
    (pairWith (fun a => secondWord (firstWord (secondWord a)))
      (pairWith (fun a => g (pairWith firstWord (fun a => firstWord (firstWord (secondWord a))) a))
        (fun a => secondWord (secondWord a))))

/-- Build only while the remaining list is nonempty. -/
def mapStep (g : W → W) : W → W :=
  condWord (fun a => nonemptyWord (firstWord (secondWord a))) (mapBuild g) (fun a => a)

theorem mapStep_polyTime (g : W → W) (hg : PolyTime g) : PolyTime (mapStep g) := by
  have r : PolyTime (fun a => firstWord (secondWord a)) :=
    polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
  refine condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime r) ?_ polyTime_id
  refine pairWith_polyTime _ _ firstWord_polyTime (pairWith_polyTime _ _
    (polyTime_comp (g:=secondWord) secondWord_polyTime r) (pairWith_polyTime _ _ ?_
      (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)))
  exact polyTime_comp (g:=g) hg (pairWith_polyTime _ _ firstWord_polyTime
    (polyTime_comp (g:=firstWord) firstWord_polyTime r))

theorem mapStep_cons (g : W → W) (ctx x r out : W) :
    mapStep g (pairWords ctx (pairWords (pairWords x r) out))=
      pairWords ctx (pairWords r (pairWords (g (pairWords ctx x)) out)) := by
  simp [mapStep,condWord_spec,nonemptyWord_spec,pairWords_ne_nil,mapBuild,pairWith]

theorem mapStep_nil (g : W → W) (ctx out : W) :
    mapStep g (pairWords ctx (pairWords [] out))=pairWords ctx (pairWords [] out) := by
  simp [mapStep,condWord_spec,nonemptyWord_spec]

theorem iter_mapStep (g : W → W) (ctx : W) :
    ∀(xs : List W) (out : W) (k : Nat), xs.length≤k →
      iter (mapStep g) k (pairWords ctx (pairWords (encodeList xs) out))=
        pairWords ctx (pairWords [] (revOnto (xs.map (fun x => g (pairWords ctx x))) out)) := by
  intro xs
  induction xs with
  | nil =>
    intro out k _
    have hfix : ∀j, iter (mapStep g) j (pairWords ctx (pairWords [] out))=
        pairWords ctx (pairWords [] out) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [iter_succ,mapStep_nil,ih]
    exact hfix k
  | cons x xs ih =>
    intro out k hk
    obtain ⟨k',rfl⟩ : ∃k', k=k'+1 := ⟨k-1,by simp at hk; omega⟩
    rw [iter_succ,show encodeList (x::xs)=pairWords x (encodeList xs) from rfl,mapStep_cons,
      ih _ k' (by simp at hk; omega)]
    rfl

/-! ## Size accounting -/

theorem powerBound_mono (c k : Nat) {n m : Nat} (h : n≤m) : powerBound c k n≤powerBound c k m := by
  simp only [powerBound_eq]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)

/-- Context plus remaining-list size of a state. -/
def mapJ (a : W) : Nat := (firstWord a).length+(firstWord (secondWord a)).length

theorem mapJ_le (a : W) : mapJ a≤a.length := by
  have h1 := projections_length a
  have h2 := projections_length (secondWord a)
  unfold mapJ; omega

theorem mapStep_size (g : W → W) (c k : Nat) (hP : ∀w, (g w).length≤powerBound c k w.length)
    (a : W) : mapJ (mapStep g a)≤mapJ a ∧
      (mapStep g a).length≤a.length+(2*powerBound c k (2*mapJ a+1)+3) := by
  rw [mapStep,condWord_spec,nonemptyWord_spec]
  by_cases hr : firstWord (secondWord a)=[]
  · simp [hr]
  · simp only [hr,ne_eq,not_false_eq_true,decide_true,List.headD_cons,ite_true]
    have s1 := pairShape a
    have s2 := pairShape (secondWord a)
    have s3 := pairShape (firstWord (secondWord a))
    have hy := hP (pairWords (firstWord a) (firstWord (firstWord (secondWord a))))
    have hm : powerBound c k (pairWords (firstWord a) (firstWord (firstWord (secondWord a)))).length≤
        powerBound c k (2*mapJ a+1) := by
      apply powerBound_mono
      simp only [pairWords,List.length_append,List.length_replicate,List.length_cons,mapJ]
      omega
    simp only [mapBuild,pairWith,mapJ,firstWord_pair,secondWord_pair]
    simp only [pairWords,List.length_append,List.length_replicate,List.length_cons] at hy ⊢
    constructor
    · omega
    · unfold mapJ at hm
      simp only [pairWords,List.length_append,List.length_replicate,List.length_cons] at hm
      omega

theorem iter_mapStep_size (g : W → W) (c k : Nat) (hP : ∀w, (g w).length≤powerBound c k w.length) :
    ∀(i : Nat) (a : W), mapJ (iter (mapStep g) i a)≤mapJ a ∧
      (iter (mapStep g) i a).length≤a.length+i*(2*powerBound c k (2*mapJ a+1)+3) := by
  intro i
  induction i with
  | zero => intro a; simp
  | succ i ih =>
    intro a
    obtain ⟨h1,h2⟩ := ih a
    obtain ⟨s1,s2⟩ := mapStep_size g c k hP (iter (mapStep g) i a)
    have hm := powerBound_mono c k (show 2*mapJ (iter (mapStep g) i a)+1≤2*mapJ a+1 by omega)
    rw [iter_succ_outer]
    refine ⟨by omega,?_⟩
    rw [Nat.succ_mul]
    omega

theorem mapStep_iterate_polyTime (g : W → W) (hg : PolyTime g) : PolyTime (iterateWord (mapStep g)) := by
  obtain ⟨c,k,hP⟩ := polyTime_output_length hg
  apply iterateWord_polyTime (mapStep g) (mapStep_polyTime g hg)
    (fun L => L+L*(2*powerBound c k (2*L+1)+3))
    (PolynomialBound.identity.add (PolynomialBound.identity.mul
      (((PolynomialBound.constant 2).mul ((PolynomialBound.power c k).comp
        (((PolynomialBound.constant 2).mul PolynomialBound.identity).add (PolynomialBound.constant 1)))).add
        (PolynomialBound.constant 3))))
  intro L a b hlen i hi
  obtain ⟨_,h2⟩ := iter_mapStep_size g c k hP i a
  have hJ := mapJ_le a
  have hm := powerBound_mono c k (show 2*mapJ a+1≤2*L+1 by omega)
  have hi' : i*(2*powerBound c k (2*mapJ a+1)+3)≤L*(2*powerBound c k (2*L+1)+3) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## The registered map -/

/-- `mapWith g (pairWords ctx (encodeList xs)) = encodeList (xs.map (fun x => g (pairWords ctx x)))`. -/
def mapWith (g : W → W) (w : W) : W :=
  revListW (secondWord (secondWord
    (iterateWith (mapStep g) (pairWith firstWord (pairWith secondWord (constWord []))) (fun w => w) w)))

theorem mapWith_spec (g : W → W) (ctx : W) (xs : List W) :
    mapWith g (pairWords ctx (encodeList xs))=encodeList (xs.map (fun x => g (pairWords ctx x))) := by
  have hk : xs.length≤(pairWords ctx (encodeList xs)).length := by
    have := encodeList_length xs
    rw [Complexity.pairWords_length]; omega
  have e : (pairWords (encodeList xs) (constWord [] (pairWords ctx (encodeList xs))))=
      pairWords (encodeList xs) (encodeList []) := rfl
  simp only [mapWith,iterateWith,pairWith,firstWord_pair,secondWord_pair]
  rw [e,iter_mapStep g ctx xs _ _ hk]
  simp only [firstWord_pair,secondWord_pair]
  rw [revOnto_encodeList,List.append_nil,revListW_spec,List.reverse_reverse]

theorem mapWith_polyTime (g : W → W) (hg : PolyTime g) : PolyTime (mapWith g) :=
  polyTime_comp (g:=revListW) revListW_polyTime
    (polyTime_comp (g:=secondWord) secondWord_polyTime
      (polyTime_comp (g:=secondWord) secondWord_polyTime
        (iterateWith_polyTime _ _ _ (mapStep_iterate_polyTime g hg)
          (pairWith_polyTime _ _ firstWord_polyTime
            (pairWith_polyTime _ _ secondWord_polyTime (constWord_polyTime [])))
          polyTime_id)))

end ConvexUnfolding.SectionI.Reg
