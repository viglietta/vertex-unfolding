import VertexDecision.UniversalBounds
import VertexDecision.StrictTree

noncomputable section
namespace VertexDecision.Universal.Bar
open Flare Relation

inductive Node
  | stem
  | inlet
  | fork
  | arm (left : Bool) (i : Fin 18)
  deriving DecidableEq, Fintype

open Node

def parent : Node → Node
  | stem => stem
  | inlet => stem
  | fork => inlet
  | arm l i => if i.val = 0 then fork else arm l ⟨i.val-1,by omega⟩

def depth : Node → ℕ
  | stem => 0
  | inlet => 1
  | fork => 2
  | arm _ i => i.val+3

theorem desc (i : Node) (h : i ≠ stem) : depth (parent i) < depth i := by
  cases i with
  | stem => contradiction
  | inlet => decide
  | fork => decide
  | arm b j => simp only [parent]; split <;> simp only [depth] <;> omega

def tree : StrictTree.Tree Node :=
  ⟨stem,parent,fun i => depth i,fun i h => by exact_mod_cast desc i h⟩

def line : ℕ → XY
  | 0 => (8750000,-80000000)
  | 1 => (11250000,-80000000)
  | 2 => (28750000,-80000000)
  | 3 => (31250000,-80000000)
  | 4 => (48750000,-80000000)
  | 5 => (51250000,-80000000)
  | 6 => (60000000,-71250000)
  | 7 => (60000000,-68750000)
  | 8 => (60000000,-51250000)
  | 9 => (60000000,-48750000)
  | 10 => (60000000,-31250000)
  | 11 => (60000000,-28750000)
  | 12 => (60000000,-11250000)
  | 13 => (60000000,-8750000)
  | 14 => (51250000,0)
  | 15 => (48750000,0)
  | 16 => (31250000,0)
  | _ => (28750000,0)

def hand (b : Bool) (p : XY) : XY := (if b then -p.1 else p.1,p.2)

def joint : Node → XY
  | stem => (0,-108750000)
  | inlet => (0,-91250000)
  | fork => (0,-88750000)
  | arm b i => hand b (line i.val)

def box (c : XY) (a b : ℤ) : List XY :=
  [(c.1-a,c.2-b),(c.1+a,c.2-b),(c.1+a,c.2+b),(c.1-a,c.2+b)]

def tile (x y : ℤ) := box (10000000*x,10000000*y) 2000000 2000000
def hLink (x y : ℤ) := box (10000000*x,10000000*y) 750000 500000
def vLink (x y : ℤ) := box (10000000*x,10000000*y) 500000 750000

def core : ℕ → List XY
  | 0 => hLink 1 (-8)
  | 1 => tile 2 (-8)
  | 2 => hLink 3 (-8)
  | 3 => tile 4 (-8)
  | 4 => hLink 5 (-8)
  | 5 => tile 6 (-8)
  | 6 => vLink 6 (-7)
  | 7 => tile 6 (-6)
  | 8 => vLink 6 (-5)
  | 9 => tile 6 (-4)
  | 10 => vLink 6 (-3)
  | 11 => tile 6 (-2)
  | 12 => vLink 6 (-1)
  | 13 => tile 6 0
  | 14 => hLink 5 0
  | 15 => tile 4 0
  | 16 => hLink 3 0
  | _ => [(0,0),(10000000,-20000000),(1,10000000)]

def keep : Node → List XY
  | stem => joint inlet :: tile 0 (-10)
  | inlet => joint inlet :: joint fork :: vLink 0 (-9)
  | fork => joint fork :: joint (arm true 0) :: joint (arm false 0) :: tile 0 (-8)
  | arm b i =>
    ((line i.val :: (if i.val < 17 then [line (i.val+1)] else [])) ++ core i.val).map (hand b)

theorem retained (i : Node) (h : i ≠ stem) :
    joint i ∈ keep i ∧ joint i ∈ keep (parent i) := by
  cases i with
  | stem => contradiction
  | inlet => decide
  | fork => decide
  | arm b j => cases b <;> fin_cases j <;> decide

theorem arity (i : Node) : (keep i).length ≤ 7 := by
  cases i with
  | arm b j => simp only [keep,List.length_map]; fin_cases j <;> decide
  | _ => decide

def links : List Node := [inlet,fork] ++
  (List.finRange 18).map (arm true) ++ (List.finRange 18).map (arm false)

theorem member (i : Node) : i ∈ links ↔ i ≠ stem := by
  cases i with
  | arm b j => cases b <;> simp [links]
  | _ => decide

def point (s : ℤ) (o p : XY) : XY := (o.1+s*p.1,o.2+s*p.2)

def link {F : Type} (e : Node → F) (s : ℤ) (o : Node → XY) (i : Node) : Pin F :=
  ⟨e (parent i),e i,point s (o (parent i)) (joint i),point s (o i) (joint i)⟩

def model (s : ℤ) : Board Node where
  corners i := (keep i).map (point s 0)
  pins := links.map (link id s (fun _ => 0))
  welds := links.map (fun i => (parent i,i))

theorem acyclic (s : ℤ) (i j : Node) : (model s).adj i j ↔ tree.adj i j := by
  constructor
  · rintro ⟨p,h,k⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    change (parent x = i ∧ x = j) ∨ (parent x = j ∧ x = i) at k
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr ⟨(member x).mp hx,rfl⟩
    exact .inl ⟨(member x).mp hx,rfl⟩
  rintro (⟨h,rfl⟩|⟨h,rfl⟩)
  · exact ⟨_,List.mem_map.mpr ⟨i,(member i).mpr h,rfl⟩,.inr ⟨rfl,rfl⟩⟩
  exact ⟨_,List.mem_map.mpr ⟨j,(member j).mpr h,rfl⟩,.inl ⟨rfl,rfl⟩⟩

theorem upward {P : Node → Prop} (base : P stem)
    (step : ∀ i, i ≠ stem → P (parent i) → P i) (i : Node) : P i := by
  induction i using WellFounded.induction (measure depth).wf with
  | h i ih =>
    by_cases e : i = stem
    · exact e.symm ▸ base
    exact step i e (ih _ (desc i e))

theorem connected (s : ℤ) (i : Node) : ReflTransGen (model s).adj stem i :=
  upward (P := ReflTransGen (model s).adj stem) .refl
    (fun _ h path => path.tail ((acyclic _ _ _).mpr (.inr ⟨h,rfl⟩))) i

end VertexDecision.Universal.Bar
