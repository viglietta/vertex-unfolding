import VertexDecision.ProbeRows
import VertexDecision.PatchMeter

namespace VertexDecision.Cap.Patch.Select
open VertexDecision.Scan DiskSection

def compareAt (a b : ℚ) (n : ℕ) (i : Fin n) : (ℚ → Bool × ℕ) × ℕ :=
  let p := Meter.candidate a b ⟨_,i⟩
  (fun x => (decide (p.val ≠ x),1),p.cost)

def cutBook (a b : ℚ) (xs : List ℚ) : Cut × ℕ :=
  let n := xs.length+1
  let c := ProbeRows.search 0 (compareAt a b n) (List.finRange n) xs
  (⟨n,c.1⟩,c.2 + 2*n)

theorem cutBook_ok (a b : ℚ) (xs : List ℚ) :
    (cutBook a b xs).1 = fresh a b xs := by
  rw [← measured]
  simp only [cutBook,ProbeRows.search_eq,metered,Alg.first,Alg.choose,candidates,
    List.all_map,Function.comp_def,id_eq,compareAt,(Meter.candidate_ok _ _ _).1]

theorem cutBook_cost (a b : ℚ) (xs : List ℚ) :
    (cutBook a b xs).2 ≤ 32*(xs.length+1)^2 := by
  let n := xs.length+1
  have v := ProbeRows.search_cost 0 (compareAt a b n) (List.finRange n) xs 21 1
    (by intro; exact le_rfl) (by intros; exact le_rfl)
  rw [List.length_finRange] at v
  exact le_trans (Nat.add_le_add_right v (2*n)) (by unfold n; nlinarith)

variable (f : Input) (S : List ℚ)

def Input.book : Script × ℕ :=
  let s := cutBook f.a f.b [f.c]
  let L := lerp f.a f.b s.1
  let t := cutBook L f.c (f.a::f.b::f.c::S)
  let D := lerp L f.c t.1
  let w := cutBook D f.c (D::f.a::f.b::f.c::S)
  let W := if f.mixed then D else lerp D f.c w.1
  let z := cutBook W f.c (W::D::S)
  let Z := if f.mixed then D else lerp W f.c z.1
  let u := cutBook D f.a (W::Z::S)
  let U := lerp D f.a u.1
  let v := cutBook D f.b (W::U::Z::S)
  let V := lerp D f.b v.1
  let x := cutBook W U (V::U::Z::S)
  let X := lerp W U x.1
  let y := cutBook W V (X::V::U::Z::S)
  (⟨s.1,t.1,u.1,v.1,w.1,x.1,y.1,z.1⟩,s.2+t.2+u.2+v.2+w.2+x.2+y.2+z.2+160)

theorem Input.book_ok : (f.book S).1 = f.run S := by
  simp only [Input.book,cutBook_ok,Input.run,Input.sideCut]

theorem Input.book_cost : (f.book S).2 ≤ 300*(S.length+5)^2 := by
  dsimp only [Input.book]
  let m := S.length+5
  have small (a b : ℚ) (l : List ℚ) (len : l.length+1 ≤ m) :
      (cutBook a b l).2 ≤ 32*m^2 := (cutBook_cost a b l).trans (by gcongr)
  let z := 32*m^2
  refine le_trans (b:=z+z+z+z+z+z+z+z+160) ?_ ?_
  · apply Nat.add_le_add_right
    iterate 7 apply Nat.add_le_add
    all_goals apply small; simp only [m,List.length_cons,List.length_nil]; omega
  · unfold z m; ring_nf; omega

variable {I : Type} [DecidableEq I] (F : I → Input)

structure CutList (I : Type) where
  entries : List (I × Script)
  saved : List ℚ
  cost : ℕ

def collect : List I → CutList I
  | [] => ⟨[],[],1⟩
  | i::t =>
    let a := collect t
    let f := F i
    let q := f.book (S ++ a.saved)
    let m := (List.finRange 5).map (f.mark q.1)
    ⟨(i,q.1)::a.entries,m ++ a.saved,a.cost+q.2+S.length+1024⟩

omit [DecidableEq I] in
theorem collect_shape (steps : List I) :
    (collect S F steps).entries.map Prod.fst = steps ∧
    (collect S F steps).saved.length = 5*steps.length := by
  induction steps with
  | nil => simp [collect]
  | cons i t ih =>
    simp only [collect,List.map_cons,ih.1,List.length_append,List.length_map,
      List.length_finRange,ih.2,List.length_cons]
    exact ⟨trivial,by omega⟩

omit [DecidableEq I] in
theorem collect_cost (steps : List I) :
    (collect S F steps).cost ≤ 1 + steps.length*(400*(S.length+5*steps.length)^2) := by
  induction steps with
  | nil => simp [collect]
  | cons i t ih =>
    have a := (F i).book_cost (S ++ (collect S F t).saved)
    rw [List.length_append,(collect_shape S F t).2] at a
    rw [collect,List.length_cons,Nat.succ_mul]
    dsimp only
    have z : 1+t.length*(400*(S.length+5*t.length)^2) ≤
        1+t.length*(400*(S.length+5*(t.length+1))^2) := by gcongr;omega
    have h : 300*(S.length+5*t.length+5)^2+S.length+1024 ≤
        400*(S.length+5*(t.length+1))^2 := by nlinarith
    omega

theorem collect_ok (steps : List I) (e : steps.Nodup) :
    let p := batch F S steps
    let a := collect S F steps
    ProbeRows.read a.entries (fun i => (F i).run S) = p ∧
    a.saved = steps.flatMap (fun i => (List.finRange 5).map ((F i).mark (p i))) := by
  induction steps with
  | nil => exact ⟨rfl,rfl⟩
  | cons i t ih =>
    obtain ⟨dis,nd⟩ := List.nodup_cons.mp e
    obtain ⟨p0,p1⟩ := ih nd
    simp only [collect,batch,ProbeRows.read_cons,p0,Input.book_ok,p1,banned,
      List.flatMap_cons,Function.update_self]
    refine ⟨trivial,?_⟩
    congr 1
    apply List.flatMap_congr
    intro j h
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact dis h)]

def CutList.atIndex (l : CutList I) (i : I) : Script × ℕ :=
  let t := ProbeRows.fetch i l.entries
  let z : Cut := ⟨1,0⟩
  (t.1.getD ⟨z,z,z,z,z,z,z,z⟩, t.2+1)

theorem atIndex_ok (steps : List I) (e : steps.Nodup) (i : I) (h : i ∈ steps) :
    ((collect S F steps).atIndex i).1 = batch F S steps i := by
  rw [← (collect_ok S F steps e).1]
  have v := ProbeRows.fetch_hit (collect S F steps).entries i (by rw [(collect_shape S F steps).1]; exact h)
  obtain ⟨c,hc⟩ := v
  simp only [CutList.atIndex,ProbeRows.read,hc,Option.getD_some]

theorem atIndex_cost (l : CutList I) (i : I) : (l.atIndex i).2 ≤ l.entries.length+2 :=
  Nat.add_le_add_right (ProbeRows.fetch_cost _ _) 1

end VertexDecision.Cap.Patch.Select
