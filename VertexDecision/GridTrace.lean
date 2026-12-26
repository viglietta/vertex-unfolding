import VertexDecision.CutTrace

namespace VertexDecision.Cap.Patch.GridSweep
open DiskSection.Alg

def Triangle.evaluate (g : Triangle) (p : Point) : Q :=
  let a := DiskSection.Alg.read g.a
  let b := DiskSection.Alg.read g.b
  let c := DiskSection.Alg.read g.c
  let q := DiskSection.Alg.read p
  let x := (b.2.1-a.2.1)*(c.2.2-a.2.2)-(b.2.2-a.2.2)*(c.2.1-a.2.1)
  let y := (b.2.2-a.2.2)*(c.1-a.1)-(b.1-a.1)*(c.2.2-a.2.2)
  let z := (b.1-a.1)*(c.2.1-a.2.1)-(b.2.1-a.2.1)*(c.1-a.1)
  x*q.1+y*q.2.1+z*q.2.2-(x*a.1+y*a.2.1+z*a.2.2)

theorem Triangle.evaluate_ok (g : Triangle) (p : Point) :
    (g.evaluate p).nz = g.test p ∧ (g.evaluate p).cost = 107 := ⟨rfl,rfl⟩

variable {I J : Type} {n : ℕ} (g : Data I J n)

def Data.test (a : I → Fin n) (i : I) (r : Fin n) (e : Check I J) : Q :=
  let t := match e with
    | .inl (k,j) => (g.base j).facet (g.top j (a j)) k
    | .inr j => g.panel j
  t.evaluate (g.top i r)

variable (rows : List (Check I J))

def Data.log (a : I → Fin n) (i : I) (r : Fin n) := rows.map (g.test a i r)

def Data.tally (a : I → Fin n) (i : I) :=
  let ok := fun r => (g.log rows a i r).all Q.nz
  let tests := (List.finRange n).flatMap (g.log rows a i)
  (((List.finRange n).find? ok).getD (a i),(tests.map Q.cost).sum)

theorem Data.tally_ok (a : I → Fin n) (i : I) :
    (g.tally rows a i).1 = GridSweep.first g.score rows i a := by
  unfold Data.tally GridSweep.first inspect Data.log
  simp only [List.all_map]
  rfl

theorem Data.tally_cost (a : I → Fin n) (i : I) :
    (g.tally rows a i).2 = 107*(n*rows.length) := by
  have b (t : Fin n) :
      ((g.log rows a i t).map Q.cost).sum = 107*rows.length := by
    induction rows with
    | nil => simp [Data.log]
    | cons e t' ih =>
      rw [Data.log,List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      rw [Data.log] at ih
      rw [ih,add_comm]
      rfl
  have c (l : List (Fin n)) :
      ((l.flatMap (g.log rows a i)).map Q.cost).sum = 107*(l.length*rows.length) := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,b,List.length_cons]
      ring
  exact (c (List.finRange n)).trans (by simp)

variable [DecidableEq I] (init : Fin n)

def Data.timed : List I → (I → Fin n) × ℕ
  | [] => (fun _ => init,0)
  | i::l =>
    let p := Data.timed l
    let r := g.tally rows p.1 i
    (Function.update p.1 i r.1,r.2+p.2)

theorem Data.timed_ok (l : List I) :
    (g.timed rows init l).1 = sweep g.score rows init l ∧
    (g.timed rows init l).2 = 107*calls rows n l := by
  induction l with
  | nil => simp [Data.timed,sweep,calls]
  | cons i l h =>
    simp only [Data.timed,sweep,calls,h.1,h.2,Data.tally_ok,Data.tally_cost,Nat.mul_add,
      and_self]

end VertexDecision.Cap.Patch.GridSweep
