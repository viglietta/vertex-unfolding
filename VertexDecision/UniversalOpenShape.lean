import VertexDecision.UniversalReadPattern
import VertexDecision.RetreatRows
import VertexDecision.TreeMotion

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector
open Narrow (vertex model changeY signX)
open Shape (U V point Udata Vdata)

def straight : Turn := ⟨1,0,by norm_num⟩

def basic : Set V2 := Set.range (vertex (1/50))
def pen (r : ℝ) : Set V2 := Set.range (U r)
def tail (r : ℝ) : Set V2 := Set.range (V r)

def row (r : ℝ) (m i : ℕ) :=
  if i = m + 2 then tail r else if i = m + 1 then pen r else basic

def slope (r : ℝ) (m i : ℕ) : ℝ :=
  if i = m + 2 then r else if i = m + 1 then -r/50 else 1/50

def ridge (v : ℝ) (x : V2) := x.2 - v*x.1

structure Exit (A : Set V2) (q : V2) (v : ℝ) : Prop where
  pin : q ∈ A
  high : ∀ x ∈ A, x = q ∨ x = q + (2/5:ℝ) • ((1,-v):V2) ∨
      0 < ridge v (forward q false straight x)

def Entry (A : Set V2) (v : ℝ) := 0 ∈ A ∧ ∀ x ∈ A, ridge v x ≤ 0

variable {r L : ℝ} {m i : ℕ} {j : Bool}

theorem basic_exit : Exit basic (3,3/500) (1/50) := by
  refine ⟨⟨3,?_⟩,?_⟩
  · ext <;> norm_num [vertex,model,changeY]
  rintro _ ⟨x,rfl⟩
  fin_cases x <;> norm_num [vertex,model,changeY,Prod.ext_iff,ridge,forward,straight,
    Turn.act,signX]

theorem pen_exit (pos : 0 < r) (cap : r ≤ 1/20000) :
    Exit (pen r) (18749/6250,1/100) (-r/50) := by
  refine ⟨⟨3,?_⟩,?_⟩
  · ext <;> norm_num [U,point,Udata]
  rintro _ ⟨x,rfl⟩
  by_cases b : x = 4
  · subst x
    right; left
    ext <;> norm_num [U,point,Udata]; ring
  by_cases k : x = 3
  · subst x
    left; ext <;> norm_num [U,point,Udata]
  right; right
  fin_cases x <;> norm_num [U,point,Udata,ridge,forward,straight,Turn.act,signX] at * <;>
    linarith

theorem tail_exit (pos : 0 < r) (cap : r ≤ 1/20000) :
    Exit (tail r) (3,-2*r) r := by
  refine ⟨⟨3,?_⟩,?_⟩
  · ext <;> norm_num [V,point,Vdata]; ring
  rintro _ ⟨x,rfl⟩
  by_cases b : x = 4
  · subst x
    right; left
    ext <;> norm_num [V,point,Vdata]; ring
  by_cases k : x = 3
  · subst x
    left; ext <;> norm_num [V,point,Vdata]; ring
  right; right
  fin_cases x <;> norm_num [V,point,Vdata,ridge,forward,straight,Turn.act,signX] at * <;>
    linarith

theorem basic_entry : Entry basic (1/50) := by
  refine ⟨⟨1,?_⟩,?_⟩
  · ext <;> norm_num [vertex,model,changeY]
  rintro _ ⟨x,rfl⟩
  fin_cases x <;> norm_num [vertex,model,changeY,ridge]

theorem pen_entry (pos : 0 < r) (cap : r ≤ 1/20000) : Entry (pen r) (1/50) := by
  refine ⟨⟨1,?_⟩,?_⟩
  · ext <;> norm_num [U,point,Udata]
  rintro _ ⟨x,rfl⟩
  fin_cases x <;> norm_num [U,point,Udata,ridge]
  linarith

theorem tail_entry (pos : 0 < r) (cap : r ≤ 1/20000) : Entry (tail r) (-r/50) := by
  refine ⟨⟨1,?_⟩,?_⟩
  · ext <;> norm_num [V,point,Vdata]
  rintro _ ⟨x,rfl⟩
  fin_cases x <;> norm_num [V,point,Vdata,ridge] <;> linarith

def tip (m i : ℕ) : V2 := if i = m+1 then changedTip else Narrow.tipCorner

structure Bounds (S : Set V2) : Prop where
  span : ∀ x ∈ S, -(11/10) ≤ x.1 ∧ x.1 ≤ 5
  back : ∀ x ∈ S, 0 ≤ Narrow.height x

def Peak (S : Set V2) (p : V2) := ∀ x ∈ S, x = p ∨ x.1 ≤ 4 ∧ -(5/2) ≤ x.2 ∧ x.2 ≤ 1/50

theorem basic_bounds : Bounds basic ∧ Peak basic Narrow.tipCorner := by
  refine ⟨⟨?_,?_⟩,?_⟩ <;> rintro _ ⟨x,rfl⟩ <;> fin_cases x <;>
    norm_num [vertex,model,changeY,Narrow.tipCorner,Prod.ext_iff,Narrow.height]

theorem pen_bounds' (pos : 0 < r) (cap : r ≤ 1/20000) : Bounds (pen r) ∧ Peak (pen r) changedTip := by
  refine ⟨⟨?_,?_⟩,?_⟩ <;> rintro _ ⟨x,rfl⟩ <;> fin_cases x <;>
    norm_num [U,point,Udata,changedTip,Prod.ext_iff,Narrow.height] <;>
    repeat' first | constructor! | linarith

theorem tail_bounds (pos : 0 < r) (cap : r ≤ 1/20000) : Bounds (tail r) := by
  constructor <;> rintro _ ⟨x,rfl⟩ <;> fin_cases x <;>
    norm_num [V,point,Vdata,Narrow.height] <;> linarith

theorem row_finite (r : ℝ) (m i : ℕ) : (row r m i).Finite := by
  unfold row
  split_ifs <;> exact Set.finite_range _

theorem row_exit (pos : 0 < r) (cap : r ≤ 1/20000) (m i : ℕ) :
    Exit (row r m i) (anchor r m i) (slope r m i) := by
  unfold row anchor slope
  split_ifs
  · exact tail_exit pos cap
  · exact pen_exit pos cap
  exact basic_exit

theorem row_entry (pos : 0 < r) (cap : r ≤ 1/20000) (h : i ≤ m+1) :
    Entry (row r m (i+1)) (slope r m i) := by
  by_cases b : i = m+1
  · subst i
    simpa [row,slope] using tail_entry pos cap
  by_cases u : i = m
  · subst i
    simpa [row,slope] using pen_entry pos cap
  rw [show row r m (i+1) = basic by unfold row; split_ifs <;> first | omega | rfl,
    show slope r m i = 1/50 by unfold slope; split_ifs <;> first | omega | rfl]
  exact basic_entry

theorem row_bounds (pos : 0 < r) (cap : r ≤ 1/20000) (m i : ℕ) :
    Bounds (row r m i) := by
  unfold row
  split_ifs
  · exact tail_bounds pos cap
  · exact (pen_bounds' pos cap).1
  exact basic_bounds.1

theorem row_peak (pos : 0 < r) (cap : r ≤ 1/20000) (h : i ≤ m+1) :
    Peak (row r m i) (tip m i) := by
  unfold row tip
  split_ifs
  · omega
  · omega
  · exact (pen_bounds' pos cap).2
  exact basic_bounds.2

end VertexDecision.Ten.Opening
