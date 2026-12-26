module

public import ConvexUnfolding.Nets.Registered.CoreAssembly
public import ConvexUnfolding.Nets.Registered.Gradients

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.
Adapted for the unfolding proofs by retaining the list operations and their imports.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)

def flatW : W → W := catMapW (fun w => w)

theorem flatW_polyTime : PolyTime flatW := catMapW_polyTime _ polyTime_id 1 0 (fun x => by simp)

theorem flatW_encodeLists (ys : List (List W)) : flatW (encodeList (ys.map encodeList))=encodeList ys.flatten := by
  rw [flatW,catMapW_spec]
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons,List.flatMap_cons,List.flatten_cons,ih,Reg3.encodeList_append]

/-! ## Unary index lists -/

def rstep : W → W :=
  pairWith (Reg3.catF firstWord (constWord [true])) (Reg3.catF secondWord (pairWith firstWord (constWord [])))

theorem rstep_spec (c acc : W) : rstep (pairWords c acc)=pairWords (c++[true]) (acc++pairWords c []) := by
  simp [rstep,pairWith,Reg3.catF_spec,constWord]

def rep (j : Nat) : W := List.replicate j true

theorem iter_rstep : ∀ (k m : Nat) (L : List W),
    iter rstep k (pairWords (rep m) (encodeList L))=
      pairWords (rep (m+k)) (encodeList (L++(List.range' m k).map rep)) := by
  intro k
  induction k with
  | zero => intro m L; simp
  | succ k ih =>
    intro m L
    rw [iter_succ,rstep_spec,show rep m++[true]=rep (m+1) by simp [rep,List.replicate_succ'],
      show encodeList L++pairWords (rep m) []=encodeList (L++[rep m]) by rw [Reg3.encodeList_append]; rfl,ih]
    simp [List.range'_succ,Nat.add_assoc,Nat.add_comm 1 k]

def rangeW (w : W) : W := secondWord (iterateWith rstep (constWord (pairWords [] [])) (fun w => w) w)

theorem rangeW_spec (k : Nat) : rangeW (rep k)=encodeList ((List.range k).map rep) := by
  have h := iter_rstep k 0 []
  simp only [rangeW,iterateWith,constWord]
  rw [show (rep k).length=k by simp [rep]]
  have e : pairWords [] []=pairWords (rep 0) (encodeList []) := rfl
  rw [e,h]; simp [List.range_eq_range']

theorem rstep_polyTime : PolyTime rstep :=
  pairWith_polyTime _ _ (Reg3.catF_polyTime _ _ firstWord_polyTime (constWord_polyTime _))
    (Reg3.catF_polyTime _ _ secondWord_polyTime (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _)))

theorem rangeW_polyTime : PolyTime rangeW := by
  have hi : PolyTime (iterateWord rstep) := by
    apply Reg3.iterateWord_polyTime_of_counter rstep rstep_polyTime 2 1
    · intro a; simp [rstep,pairWith]
    · intro a; simp [rstep,pairWith,Reg3.catF_spec,constWord]
    · intro a; simp [rstep,pairWith,Reg3.catF_spec,constWord]; omega
  exact PolyTime.comp secondWord_polyTime
    (iterateWith_polyTime _ _ _ hi (constWord_polyTime _) polyTime_id)

end ConvexUnfolding.SectionI.Reg
