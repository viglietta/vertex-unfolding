import VertexDecision.CutBook
import VertexDecision.GridBook
import VertexDecision.RoofBudget

namespace VertexDecision.Scan
open Cap Cap.Patch Cap.Patch.Select DiskSection
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 370000

structure RoofBook (I : Type) (n : ℕ) where
  cuts : CutList I
  index : List (I × Fin n)
  cost : ℕ

namespace RoofBook

variable {V T P I J : Type} [DecidableEq I] {m n : ℕ}
    (W : Header V T P) (q : Recipe V T P I m) (p : ℕ) (o : I → Bool)

def unit (c : CutList I) (i : I) (r : Fin n) : PatchUnit × ℕ :=
  let a := c.atIndex i
  (⟨W.base q p o i,a.1,W.top + W.r*(r.val+1:ℚ)/((n:ℚ)+1),(q.tri i).c.isLeft,W.r⟩,a.2+20)

def catalog (fixed : J → Cap.Triangle V T P) (n : ℕ) (c : CutList I) :
    GridSweep.Catalog I J n :=
  ⟨W.base q p o,fun i r =>
    let u := unit W q p o c i r
    let h := Meter.apex u.1
    (Alg.output h, u.2+Alg.expense h), W.triangle q p ∘ fixed⟩

variable (fixed : J → Cap.Triangle V T P)
    (rows : List (GridSweep.Check I J)) (init : Fin n)

def prepare : RoofBook I n :=
  let c := collect (q.reserved p) (q.extract p o) q.steps
  let g := catalog W q p o fixed n c
  let a := g.run init rows q.steps
  ⟨c,a.1,c.cost+a.2⟩

def height (b : RoofBook I n) (init : Fin n) (i : I) :=
  GridSweep.Catalog.value init b.index i

def sample (b : RoofBook I n) (init : Fin n) (i : I) : PatchUnit × ℕ :=
  let a := b.height init i
  let u := unit W q p o b.cuts i a.1
  (u.1,a.2+u.2)

def point (b : RoofBook I n) (init : Fin n) (depth : ℚ) (i : I) (m : Row) (k : Fin 3) :=
  let a := b.sample W q p o init i
  let x := Meter.clip a.1 depth m k
  (Alg.output x,a.2+Alg.expense x)

def budget (u s l n : ℕ) :=
  1+s*(400*(u+5*s)^2)+(1+s*GridSweep.Catalog.fee s l n (s+122))

def reads (s : ℕ) := 2*s+857

local notation "c" => collect (q.reserved p) (q.extract p o) q.steps
local notation "g" => catalog W q p o fixed n c
local notation "book" => prepare W q p o fixed rows init

theorem sizes : (c).entries.length = q.steps.length ∧ (book).index.length = q.steps.length := by
  have b := congrArg List.length (collect_shape (q.reserved p) (q.extract p o) q.steps).1
  rw [List.length_map] at b
  exact ⟨b,(g).run_length init rows q.steps⟩

theorem cost_bound : (book).cost ≤
    budget (q.tiles.length+q.corners.length) q.steps.length rows.length n := by
  have x := collect_cost (q.reserved p) (q.extract p o) q.steps
  rw [show (q.reserved p).length = q.tiles.length+q.corners.length by simp [Recipe.reserved]] at x
  have h (i : I) (r : Fin n) : ((g).top i r).2 ≤ q.steps.length+122 := by
    have a := atIndex_cost c i
    rw [(sizes W q p o fixed rows init).1] at a
    have b := (Meter.apex_ok (unit W q p o c i r).1).2
    change ((c).atIndex i).2 + 20 + Alg.expense _ ≤ _
    omega
  exact Nat.add_le_add x ((g).run_cost init rows h q.steps)

theorem read_bound (depth : ℚ) (i : I) (m : Row) (k : Fin 3) :
    ((book).point W q p o init depth i m k).2 ≤ reads q.steps.length := by
  have a := atIndex_cost c i
  have h := GridSweep.Catalog.value_cost init (book).index i
  have lens := sizes W q p o fixed rows init
  rw [lens.1] at a
  rw [lens.2] at h
  have z := (Meter.clip_ok ((book).sample W q p o init i).1 depth m k).2
  change (GridSweep.Catalog.value init (book).index i).2+(((c).atIndex i).2+20)+
    Alg.expense (Meter.clip ((book).sample W q p o init i).1 depth m k) ≤ _
  unfold reads
  omega

variable (nd : q.steps.Nodup) (all : ∀ i, i ∈ q.steps)
include nd all

theorem unit_ok (i : I) (r : Fin n) :
    (unit W q p o c i r).1 = W.patch q p o i r := by
  simp only [unit,atIndex_ok _ _ _ nd i (all i),Header.patch,Recipe.scripts]

theorem catalog_ok : (g).raw = W.table q p o fixed n := by
  have e : (fun i (r : Fin n) => (((g).top i r).1)) = fun i r => (W.patch q p o i r).apex := by
    funext i r
    simp only [catalog,(Meter.apex_ok _).1,unit_ok W q p o nd all]
  exact congrArg (fun a => GridSweep.Data.mk (W.base q p o) a (W.triangle q p ∘ fixed)) e

theorem heights_ok :
    (fun i => ((book).height init i).1) =
    GridSweep.sweep (W.table q p o fixed n).score rows init q.steps := by
  rw [← catalog_ok W q p o fixed nd all]
  exact (GridSweep.Catalog.value_eq init (book).index).trans ((g).run_eq init rows q.steps)

theorem point_ok (depth : ℚ) (i : I) (m : Row) (k : Fin 3) :
    let t := GridSweep.sweep (W.table q p o fixed n).score rows init q.steps
    ((book).point W q p o init depth i m k).1 = (W.patch q p o i (t i)).clip depth m k := by
  have e := congrFun (heights_ok W q p o fixed rows init nd all) i
  simp only [point,sample,(Meter.clip_ok _ _ _ _).1,e]
  exact congrArg (fun u => PatchUnit.clip u depth m k) (unit_ok W q p o nd all i _)

end RoofBook
end VertexDecision.Scan
