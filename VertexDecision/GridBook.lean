import VertexDecision.ProbeRows

namespace VertexDecision.Cap.Patch.GridSweep
open VertexDecision.Scan

structure Catalog (I J : Type) (n : ℕ) where
  base : I → Triangle
  top : I → Fin n → Point × ℕ
  panel : J → Triangle

namespace Catalog
variable {I J : Type} {n : ℕ} (g : Catalog I J n)

def raw : Data I J n := ⟨g.base,fun i r => (g.top i r).1,g.panel⟩

def sample (i : I) (r : Fin n) : (Triangle → Bool × ℕ) × ℕ :=
  let p := g.top i r
  (fun t =>
    let a := t.evaluate p.1
    (a.nz,a.cost+1),p.2)

variable [DecidableEq I] (init : Fin n) (a : List (I × Fin n))

def value (i : I) :=
  let b := ProbeRows.fetch i a
  (b.1.getD init,b.2+1)

theorem value_cost (i : I) : (value init a i).2 ≤ a.length+2 :=
  Nat.add_le_add_right (ProbeRows.fetch_cost _ _) 1

theorem value_eq : (fun i => (value init a i).1) = ProbeRows.read a (fun _ => init) := by
  funext i
  simp only [value,ProbeRows.read]
  cases (ProbeRows.fetch i a).1 <;> rfl

def fixed : Check I J → Triangle × ℕ
  | .inl (j,i) =>
    let r := value init a i
    let v := g.top i r.1
    ((g.base i).facet v.1 j, r.2+v.2+4)
  | .inr j => (g.panel j,2)

theorem fixed_cost {k : ℕ} (h : ∀ i r, (g.top i r).2 ≤ k) (e : Check I J) :
    (g.fixed init a e).2 ≤ a.length+k+6 := by
  rcases e with ⟨j,i⟩|j
  · dsimp only [fixed]
    have c := value_cost init a i
    have v := h i (value init a i).1
    omega
  dsimp only [fixed]
  omega

variable (rows : List (Check I J))

def choose (i : I) :=
  let planes := ProbeRows.store (g.fixed init a) rows
  let z := value init a i
  let b := ProbeRows.search z.1 (g.sample i) (List.finRange n) planes.1
  (b.1,planes.2+z.2+b.2+2*n+3)

theorem choose_eq (i : I) :
    (g.choose init a rows i).1 =
      first g.raw.score rows i (ProbeRows.read a (fun _ => init)) := by
  have v := value_eq init a
  have f (r : Fin n) (e : Check I J) :
      (((g.sample i r).1 (g.fixed init a e).1).1) =
        g.raw.score (ProbeRows.read a (fun _ => init)) i r e := by
    rw [← v]
    rcases e with ⟨j,t⟩|j <;> rfl
  simp only [choose,ProbeRows.search_eq,ProbeRows.store_eq,List.all_map,Function.comp_def,
    f,first,congrFun v i]
  rfl

def fee (s r n k : ℕ) := 10+s+r*(s+k+8)+n*(k+8+r*111)

theorem choose_cost {k : ℕ} (h : ∀ i r, (g.top i r).2 ≤ k) (i : I) :
    (g.choose init a rows i).2 ≤ fee a.length rows.length n k := by
  let planes := ProbeRows.store (g.fixed init a) rows
  have p : planes.2 ≤ 1+rows.length*(a.length+k+6+2) :=
    ProbeRows.store_cost _ _ _ (g.fixed_cost init a h)
  have x := value_cost init a i
  have b := ProbeRows.search_cost (value init a i).1 (g.sample i) (List.finRange n) planes.1 k 108
    (h i) (fun _ _ => le_rfl)
  have e : planes.1.length = rows.length := by simp only [planes,ProbeRows.store_eq,List.length_map]
  rw [e,List.length_finRange] at b
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add p x) b) (2*n)) 3) (by unfold fee; ring_nf; omega)

def run : List I → List (I × Fin n) × ℕ
  | [] => ([],1)
  | i::t =>
    let l := run t
    let b := g.choose init l.1 rows i
    ((i,b.1)::l.1,l.2+b.2+1)

theorem run_length (steps : List I) : (g.run init rows steps).1.length = steps.length := by
  induction steps <;> simp_all only [run,List.length_cons,List.length_nil]

theorem run_cost {k : ℕ} (h : ∀ i r, (g.top i r).2 ≤ k) (steps : List I) :
    (g.run init rows steps).2 ≤ 1 + steps.length*fee steps.length rows.length n k := by
  induction steps with
  | nil => simp [run]
  | cons i t ih =>
    have c := g.choose_cost init (g.run init rows t).1 rows h i
    rw [g.run_length] at c
    rw [run,List.length_cons,Nat.succ_mul]
    dsimp only
    have b : fee t.length rows.length n k + 1 ≤ fee (t.length+1) rows.length n k := by
      unfold fee;ring_nf;omega
    have y := Nat.mul_le_mul_left t.length b
    rw [mul_add,mul_one] at y
    omega

theorem run_eq (steps : List I) :
    ProbeRows.read (g.run init rows steps).1 (fun _ => init) =
      sweep g.raw.score rows init steps := by
  induction steps with
  | nil => rfl
  | cons i t ih => simp only [run,ProbeRows.read_cons,g.choose_eq,ih,sweep]

theorem run_matches_trace (steps : List I) :
    ProbeRows.read (g.run init rows steps).1 (fun _ => init) =
      (g.raw.timed rows init steps).1 :=
  (g.run_eq init rows steps).trans (g.raw.timed_ok rows init steps).1.symm

end Catalog
end VertexDecision.Cap.Patch.GridSweep
