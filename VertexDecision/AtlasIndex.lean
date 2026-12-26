import VertexDecision.AtlasChart

namespace VertexDecision.Trace.Build.Atlas
open Scan

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def trim : List X → List X × ℕ
  | [] => ([],0)
  | x :: l =>
    let v := trim l
    let k := Restrict.probe x v.1
    (if k.1 < v.1.length then v.1 else x::v.1,v.2+k.2+1)

theorem trim_ok (l : List X) : (trim l).1 = l.dedup ∧ (trim l).2 ≤ l.length^2 := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x l ih =>
    rw [trim]
    dsimp only
    rw [Restrict.probe_eq,ih.1]
    constructor
    · by_cases a : x ∈ l.dedup
      · rw [ite_eq_left (List.idxOf_lt_length_of_mem a),List.dedup_cons_of_mem' a]
      · rw [List.idxOf_eq_length_iff.mpr a,ite_eq_right (Nat.lt_irrefl _),
          List.dedup_cons_of_notMem' a]
    rw [List.length_cons]
    have h := (List.dedup_sublist l).length_le
    nlinarith [ih.2]

structure Index (X : Type) where
  order : List X
  rows : List (X × ℕ)
  work : ℕ

def index (xs : List X) : Index X :=
  let t := trim xs
  let v := xs.map fun x => (x,Restrict.probe x t.1)
  ⟨t.1,v.map (fun z => (z.1,z.2.1)),t.2+(v.map fun z => z.2.2+1).sum⟩

theorem lookup_order (l : List X) : (index l).order = l.dedup := (trim_ok l).1

theorem index_rows (l : List X) :
    (index l).rows = l.map (fun x => (x,l.dedup.idxOf x)) := by
  simp only [index,List.map_map,Function.comp_def,Restrict.probe_eq,(trim_ok l).1]

theorem index_work (l : List X) : (index l).work ≤ l.length^2 + l.length*(l.length+1) := by
  dsimp only [index]
  rw [List.map_map]
  refine Nat.add_le_add (trim_ok l).2 (sum_bound _ _ _ ?_)
  intro i _
  simp only [Function.comp_apply,Restrict.probe_eq,(trim_ok l).1]
  exact Nat.succ_le_succ (List.dedup_sublist l).length_le

theorem idx_map (e : X → Y) (h : Function.Injective e) (l : List X) (x : X) :
    (l.map e).idxOf (e x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    by_cases b : z = x
    · simp [b]
    · simp [ih,h.eq_iff,b]

variable [Fintype X] (l : Listing X)

theorem label_order : order l.names = l.unique := by
  unfold order
  apply List.ext_getElem
  · simp [l.length]
  intro i a b
  rw [List.getElem_map,List.getElem_finRange]
  rfl

theorem label_index (e : X → Y) (h : Function.Injective e) (x : X) :
    ((index (l.data.map e)).order).idxOf (e x) = (l.names x).val := by
  rw [lookup_order,List.dedup_map_of_injective h,idx_map e h]
  rfl

theorem numbered (e : X → Y) (h : Function.Injective e) :
    (index (l.data.map e)).rows = l.data.map fun x => (e x,(l.names x).val) := by
  simp only [index_rows,List.map_map,Function.comp_def,List.dedup_map_of_injective h,idx_map e h]
  rfl

end VertexDecision.Trace.Build.Atlas
