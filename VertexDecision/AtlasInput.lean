import VertexDecision.AtlasFees

namespace VertexDecision.Trace.Build.Atlas
open Scan VertexDecision.Array Cap

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 250000
set_option Elab.async false

variable {n m : ℕ} (Q : Fin m → Equation (Fin n)) (d : Tokens)
local notation "U" => Skeleton.Panels (boards Q)
local notation "E" => Skeleton.Arm (boards Q)
local notation "R" => Kit.Flag (printKit Q)

structure Numbered (X Y Z : Type) where
  panel : Index X
  arm : Index Y
  corner : Index (ℕ × Z)
  tree : Graph M
  output : Output Z
  work : ℕ

def input {T : Type} [DecidableEq T] (b : Book M T) (c : Glue M T) :
    Numbered U E T :=
  let s := prepare Q d
  let y := generate b c s
  ⟨people Q d,hinges Q d,points Q d b,s,y.1,boardTime Q d b+prepareTime Q d b+y.2⟩

def total (b : ℕ) := gridBudget b + prepLimit b + rate b

open Pins
theorem prep_growth {b : ℕ} (h : 1 ≤ b) : Growth b (prepLimit b) (prepLimit 1) 2 := by
  let v := Growth.linear b
  let k := Growth.constant b
  have L (s : ℕ) : Growth b (s*b) (s*1) 1 := (k s).mul v
  have N (s : ℕ) : Growth b (numberFee (s*b)) (numberFee (s*1)) 2 :=
    ((L s).pow 2).add ((L s).mul ((L s).add (k 1) h)) h
  have c := ((L 8).add (L 9) h).add ((k 2).mul (L 10)) h
  have a := (k 4).mul (((k footprint).add (L 96) h).add (k 2) h)
  have y := c.mul (a.add (k 1) h)
  have z := (((k 2).mul (L 10)).add (k 1) h).mul ((L 9).add (k 1) h)
  have w := ((k 6).mul (L 10)).mul (k patchBudget)
  have u := ((y.add z h).add w h).add (L 162) h
  exact (((N 9).add (N 10) h).add (N 162) h).add u h

theorem grid_growth {b : ℕ} (h : 1 ≤ b) : Growth b (gridBudget b) (gridBudget 1) 2 := by
  let v := Growth.linear b
  let c := Growth.constant b
  have g := ((c 162).mul v).add ((c 10).mul v) h
  have d := ((((c 2).mul v).mul (c patchBudget)).add
    (((c 96).mul v).mul (((c 7).mul v).add (c 2) h)) h).add
      (((c 4).mul v).mul ((c footprint).add ((c 96).mul v) h)) h
  exact d.add (g.mul (g.add (c 1) h)) h

theorem total_growth {b : ℕ} (h : 1 ≤ b) : Growth b (total b) (total 1) 3 :=
  ((grid_growth h).add (prep_growth h) h).add (rate_growth h) h

theorem timed_input {b : ℕ} (k : panelBudget (n+3*m) ≤ b) :
    let z := input Q d atlas glue
    z.tree = graph Q ∧ z.output = (build atlas (source Q)).1 ∧ z.work ≤ total b := by
  have y := draw_ok Q k
  dsimp only [input]
  rw [prepare_eq,boardTime_eq]
  exact ⟨rfl,y.1,Nat.add_le_add
    (Nat.add_le_add (gridWork_le Q k) (prepareTime_le Q d k)) y.2⟩

open scoped Classical

theorem table_ids :
    let z := input Q d atlas glue
    z.panel.rows = (panelList Q).data.map (fun u => (u,ident Q u)) ∧
    z.arm.rows = (armList Q).data.map (fun e => (e,(armId Q e).val)) ∧
    z.arm.order = order (armId Q) ∧
    z.corner.rows = (flagList Q).data.map (fun x => (indexPair Q x,(flagId Q x).val)) ∧
    z.corner.order = (order (flagId Q)).map (indexPair Q) := by
  refine ⟨numbered_panels Q d,(numbered_arms Q d).1,(numbered_arms Q d).2,flag_ids Q d,?_⟩
  dsimp only [input,points,flagId]
  rw [all_codes,lookup_order,List.dedup_map_of_injective (pair_inj Q),label_order]
  rfl

end VertexDecision.Trace.Build.Atlas
