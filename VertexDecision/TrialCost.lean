import VertexDecision.TrialPrinter

namespace VertexDecision.DiskSection.Alg

variable {D E : Type} [DecidableEq D] [DecidableEq E]

def charge {I : Type} (xs : List I) (f : I → ℕ) : ℕ := (xs.map f).sum

theorem charge_le {I : Type} (xs : List I) (f : I → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, f x ≤ B) : charge xs f ≤ xs.length*B := by
  induction xs with
  | nil => simp [charge]
  | cons x xs ih =>
    have l := h x (by simp)
    have r := ih (fun y e => h y (by simp [e]))
    simpa [charge,Nat.add_mul,Nat.add_comm] using Nat.add_le_add l r

def volume (rows : Rows) := rows.length + charge rows List.length

theorem row_length {rows : Rows} {x y : P} :
    (pickRow rows x y).length ≤ volume rows := by
  unfold pickRow choose
  cases h : rows.find? (fun xs => decide (x ∈ xs ∧ y ∈ xs)) with
  | none => simp
  | some z =>
    have p := List.mem_of_find?_eq_some h
    change z.length ≤ _
    apply le_trans _ (Nat.le_add_left _ _)
    have e : ∀ u : Rows, z ∈ u → z.length ≤ charge u List.length := by
      intro u
      induction u with
      | nil => simp
      | cons a t ih =>
        intro a'
        change z.length ≤ a.length + charge t List.length
        rcases List.mem_cons.mp a' with rfl | l
        · omega
        · exact (ih l).trans (Nat.le_add_left _ _)
    exact e rows p

theorem add_cost (x y : Q) : (x+y).cost = x.cost+y.cost+1 := rfl
theorem sub_cost (x y : Q) : (x-y).cost = x.cost+y.cost+1 := rfl
theorem mul_cost (x y : Q) : (x*y).cost = x.cost+y.cost+1 := rfl
theorem div_cost (x y : Q) : (x/y).cost = x.cost+y.cost+1 := rfl
theorem read_cost (x : ℚ) : (Q.read x).cost = 1 := rfl

namespace Frame

variable (z : Frame) (j : Fin 4) (k : Fin 29) (i : Index) (t : ℚ) (xs : List P) (rows : Rows)

theorem panel_costs : (z.panel j i t).1.cost = 11 ∧ (z.panel j i t).2.1.cost = 97 ∧
    (z.panel j i t).2.2.cost = 171 := by
  simp only [panel,atLevel,origin,base,hand,vy,vx,grad,read,orient,rise,bias,centerQ,slope,
    offset,h,E,F,add_cost,sub_cost,mul_cost,div_cost,read_cost]
  decide

theorem top_costs : (z.top j k t).1.cost = 5 ∧ (z.top j k t).2.1.cost = 27 ∧
    (z.top j k t).2.2.cost = 95 := by
  simp only [top,atLevel,base,grad,read,orient,rise,bias,centerQ,add_cost,sub_cost,mul_cost,
    div_cost,read_cost]
  decide

theorem panel_cost : expense (z.panel j i t) = 279 := by
  rw [expense,(z.panel_costs j i t).1,(z.panel_costs j i t).2.1,(z.panel_costs j i t).2.2]

theorem top_cost : expense (z.top j k t) = 127 := by
  rw [expense,(z.top_costs j k t).1,(z.top_costs j k t).2.1,(z.top_costs j k t).2.2]

theorem test_cost : (z.panelEval j k t i).cost = 703 := by
  simp only [panelEval,orient,add_cost,sub_cost,mul_cost,div_cost,read_cost,
    (z.panel_costs j i z.t).1,(z.panel_costs j i z.t).2.1,
    (z.panel_costs j (next i) z.t).1,(z.panel_costs j (next i) z.t).2.1,
    (z.top_costs j k t).1,(z.top_costs j k t).2.1,origin,base,read]

theorem wall_cost :
    (detect (z.origin i) (z.origin (next i)) xs (z.panel j i 1)).cost ≤ 400 := by
  unfold detect weight
  split <;> simp only [orient,rise,add_cost,sub_cost,mul_cost,read_cost,origin,base,read,
    (z.panel_costs j i 1).1,(z.panel_costs j i 1).2.1,(z.panel_costs j i 1).2.2] <;> decide

def seamWork (z : Frame) (rows : Rows) (j : Fin 4) (i : Index) : ℕ :=
  let xs := z.sideRows rows i
  let a := z.origin i
  let b := z.origin (next i)
  charge rows (fun r => 20*r.length+1) +
    charge xs (fun x => (orient a b (read x)).cost+1) +
    (detect a b xs (z.panel j i 1)).cost+1

theorem seam_le : z.seamWork rows j i ≤ 36*volume rows+401 := by
  have a : charge rows (fun r => 20*r.length+1) ≤ 20*volume rows := by
    induction rows with
    | nil => simp [charge,volume]
    | cons r rows ih =>
      unfold volume charge at *
      simp only [List.length_cons,List.map_cons,List.sum_cons] at *
      omega
  have b := charge_le (z.sideRows rows i)
    (fun x => (orient (z.origin i) (z.origin (next i)) (read x)).cost+1) 16
    (fun _ _ => le_rfl)
  have c : (z.sideRows rows i).length ≤ volume rows := row_length
  have d := z.wall_cost j i (z.sideRows rows i)
  dsimp only [seamWork]
  omega

def driftWork (z : Frame) (rows : Rows) :=
  charge (List.finRange 4) (fun j => charge (List.finRange 3)
    (fun u => z.seamWork rows j (Chart.seamIndex u)))

def tipWork (z : Frame) (j : Fin 4) (t : ℚ) :=
  charge (List.finRange 29) (fun k => charge (List.finRange 28)
    (fun i => (z.panelEval j k t i).cost+1))

def drawWork (z : Frame) (rows : Rows) (t : ℚ) :=
  let j := z.seam rows
  let k := z.tipIdx j t
  29*z.driftWork rows + z.tipWork j t + expense (z.top j k t) +
    charge (List.finRange 28) (fun i => expense (z.panel j i z.t))

theorem draw_le : z.drawWork rows t ≤ 800000+13000*volume rows := by
  let p := z.seam rows
  have a : z.driftWork rows ≤ 4*(3*(36*volume rows+401)) := by
    unfold driftWork
    apply le_trans (charge_le _ _ (3*(36*volume rows+401)) _)
    · simp
    intro j _
    simpa using charge_le (List.finRange 3) (fun u => z.seamWork rows j (Chart.seamIndex u))
      (36*volume rows+401) (fun _ _ => z.seam_le _ _ _)
  have b : z.tipWork p t ≤ 29*(28*704) := by
    unfold tipWork
    apply le_trans (charge_le _ _ (28*704) _)
    · simp
    intro k _
    simpa using charge_le (List.finRange 28) (fun i => (z.panelEval p k t i).cost+1)
      704 (fun i _ => by rw [test_cost])
  have c := charge_le (List.finRange 28) (fun i => expense (z.panel p i z.t))
    279 (fun i _ => by rw [panel_cost])
  rw [List.length_finRange] at c
  unfold drawWork
  dsimp only
  rw [top_cost]
  unfold p at b c
  omega

end Frame

namespace Printer

variable (a : Printer D E)

def diskWork (d : D) :=
  let h := tower (a.exponent d)
  29*h.cost + 200*((a.frames d).drawWork a.rows h.val+1)

def arithmeticWork := charge a.net.nodes a.diskWork

def arithmeticBudget (n b w : ℕ) :=
  n*(29*(2*(armBits b+(n+30)*n)+1)+200*(800001+13000*w))

theorem arithmetic_bound (h : a.net.Complete) :
    a.arithmeticWork ≤ arithmeticBudget a.net.nodes.length a.bits (volume a.rows) := by
  apply charge_le
  intro d _
  dsimp only [diskWork]
  rw [tower_cost,exponent]
  have t := Nat.mul_le_mul_left (a.net.nodes.length+30) (h.limit d)
  have u := (a.frames d).draw_le (tower (a.exponent d)).val a.rows
  unfold exponent at u
  omega

end Printer

end VertexDecision.DiskSection.Alg
