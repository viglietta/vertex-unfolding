import Blooming.SearchCodes
import Bridge.GateInitTools
import ConvexUnfolding.Nets.Registered.RegTools

namespace Bloom.Search.Binary.Gen
open Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps GateInit
open SectionI.Reg (rep rangeW rangeW_polyTime rangeW_spec mapWith mapWith_spec mapWith_polyTime)
open SectionF.RegisteredListFold (foldWord foldWord_polyTime foldWord_spec encodeList)
open SectionF.RegisteredSelection (appendWord appendWord_polyTime appendWord_pair)

variable {A B : Type} {w : A → Word} {v : B → Word}
    {f g h : A → Word} {a b : A → Nat} {p q : A → Bool}

def Fast (w f : A → Word) : Prop :=
  ∃ u : Word → Word, PolyTime u ∧ ∀ x, u (w x) = f x

abbrev Len (w : A → Word) (a : A → Nat) := Fast w (fun x => rep (a x))
abbrev Bit (w : A → Word) (p : A → Bool) := Fast w (fun x => [p x])

theorem Fast.self (w : A → Word) : Fast w w := ⟨_,polyTime_id,fun _ => rfl⟩
theorem Fast.done {f : Word → Word} (e : Fast (fun x => x) f) : PolyTime f := by
  obtain ⟨g,p,u⟩ := e
  exact polyTime_congr u p

theorem Fast.const (x : Word) : Fast w (fun _ => x) := ⟨_,const_poly x,fun _ => rfl⟩
theorem Fast.change (u : Fast w f) (e : ∀ x, f x = g x) : Fast w g := (funext e : f = g) ▸ u

theorem Fast.via (u : Fast w f) (j : B → A) (e : Fast v (fun x => w (j x))) :
    Fast v (fun x => f (j x)) := by
  obtain ⟨r,rp,hr⟩ := u
  obtain ⟨s,sp,hs⟩ := e
  exact ⟨_,rp.comp sp,fun x => by rw [Function.comp_apply,hs,hr]⟩

theorem Fast.call (u : Fast w f) {r : Word → Word} (rp : PolyTime r) :
    Fast w (fun x => r (f x)) := by
  obtain ⟨s,sp,hs⟩ := u
  exact ⟨_,rp.comp sp,fun x => by rw [Function.comp_apply,hs]⟩

theorem Fast.cat (u : Fast w f) (z : Fast w g) : Fast w (fun x => f x ++ g x) := by
  obtain ⟨r,rp,hr⟩ := u
  obtain ⟨s,sp,hs⟩ := z
  exact ⟨_,cat_poly rp sp,fun x => by rw [hr,hs]⟩

theorem Fast.pair (u : Fast w f) (z : Fast w g) : Fast w (fun x => pairWords (f x) (g x)) := by
  obtain ⟨r,rp,hr⟩ := u
  obtain ⟨s,sp,hs⟩ := z
  exact ⟨_,pair_poly rp sp,fun x => by rw [hr,hs]⟩

theorem Fast.take (u : Fast w f) (z : Len w a) : Fast w (fun x => (f x).take (a x)) := by
  obtain ⟨r,rp,hr⟩ := u
  obtain ⟨s,sp,hs⟩ := z
  exact ⟨_,take_poly rp sp,fun x => by simp [hr,hs,rep]⟩

theorem Fast.drop (u : Fast w f) (z : Len w a) : Fast w (fun x => (f x).drop (a x)) := by
  obtain ⟨r,rp,hr⟩ := u
  obtain ⟨s,sp,hs⟩ := z
  exact ⟨_,drop_poly rp sp,fun x => by simp [hr,hs,rep]⟩

theorem Fast.eq (u : Fast w f) (z : Fast w g) :
    Bit w (fun x => decide (f x = g x)) := by
  obtain ⟨r,rp,hr⟩ := u
  obtain ⟨s,sp,hs⟩ := z
  exact ⟨_,eq_poly rp sp,fun x => by rw [hr,hs]⟩

theorem Fast.len (u : Fast w f) : Len w (fun x => (f x).length) := by
  obtain ⟨r,rp,hr⟩ := u
  exact ⟨_,repeat_poly true rp,fun x => by rw [hr];rfl⟩

theorem Bit.branch (c : Bit w p) (u : Fast w f) (z : Fast w g) :
    Fast w (fun x => if p x then f x else g x) := by
  obtain ⟨r,rp,hr⟩ := u
  obtain ⟨s,sp,hs⟩ := z
  obtain ⟨e,ep,he⟩ := c
  exact ⟨_,cond_poly ep rp sp,fun x => by rw [hr,hs,he]; rfl⟩

theorem Bit.const (b : Bool) : Bit w (fun _ => b) := Fast.const _
theorem Len.const (i : Nat) : Len w (fun _ => i) := Fast.const _
theorem Len.add (u : Len w a) (v : Len w b) : Len w (fun x => a x+b x) :=
  (u.cat v).change fun _ => by simp [rep]
theorem Len.times (i : Nat) (u : Len w a) : Len w (fun x => i*a x) := by
  induction i with
  | zero => exact (Len.const 0).change fun _ => by simp
  | succ i ih => exact (ih.add u).change fun _ => by simp [Nat.succ_mul]

theorem Len.code (u : Len w a) : Fast w (fun x => unary (a x)) := u.cat (Fast.const _)

abbrev Mark (a : A → Nat) := (x : A) × Fin (a x)
def more (w : A → Word) (a : A → Nat) (x : Mark a) := pairWords (w x.1) (rep x.2.val)

theorem outer (w : A → Word) (a : A → Nat) : Fast (more w a) (fun x => w x.1) :=
  ⟨_,firstWord_polyTime,fun _ => firstWord_pair _ _⟩
theorem idx (w : A → Word) (a : A → Nat) : Len (more w a) (fun x => x.2.val) :=
  ⟨_,secondWord_polyTime,fun _ => secondWord_pair _ _⟩

theorem Fast.lift (u : Fast w f) (a : A → Nat) :
    Fast (more w a) (fun x => f x.1) := u.via Sigma.fst (outer _ _)

def combine (xs : Word) := foldWord appendWord (pairWords [] xs)

theorem combine_time : PolyTime combine := by
  have fold := foldWord_polyTime _ appendWord_polyTime 1 0 (by
    intro acc x; rw [appendWord_pair,List.length_append]; omega)
  exact fold.comp (pair_poly (const_poly []) polyTime_id)

theorem combine_ok (xs : List Word) : combine (encodeList xs) = xs.flatten := by
  rw [combine,foldWord_spec]
  suffices ∀ a, xs.foldl (fun x y => appendWord (pairWords x y)) a = a ++ xs.flatten by
    simpa using this []
  induction xs with
  | nil => intro a; simp
  | cons x xs ih => intro a; rw [List.foldl_cons,ih,appendWord_pair,List.flatten_cons,List.append_assoc]

theorem enum_eq (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,List.range_succ_eq_map,←ih,List.map_map]
    rfl

theorem loop {u : Mark a → Word} (len : Len w a) (h : Fast (more w a) u) :
    Fast w (fun x => (List.finRange (a x)).flatMap fun i => u ⟨x,i⟩) := by
  obtain ⟨r,rp,hr⟩ := h
  have ps := ((Fast.self w).pair (len.call rangeW_polyTime)).call (mapWith_polyTime _ rp)
  refine (ps.call combine_time).change fun x => ?_
  rw [rangeW_spec,mapWith_spec,combine_ok,←enum_eq]
  simp only [List.map_map,List.flatMap_def,Function.comp_def]
  have e : (fun j : Fin (a x) => r (pairWords (w x) (rep j.val))) =
      fun i => u ⟨x,i⟩ := funext (fun i => hr ⟨x,i⟩)
  rw [e]

theorem Len.mul (u : Len w a) (v : Len w b) : Len w (fun x => a x*b x) := by
  refine (loop u (v.lift a)).change fun x => ?_
  have e (xs : List (Fin (a x))) :
      (xs.flatMap fun _ => rep (b x)) = rep (xs.length*b x) := by
    induction xs with
    | nil => simp [rep]
    | cons j xs ih => rw [List.flatMap_cons,ih,List.length_cons,Nat.succ_mul,
        rep,rep,rep,Nat.add_comm,List.replicate_add]
  exact (e (List.finRange _)).trans (by rw [List.length_finRange])

end Bloom.Search.Binary.Gen
