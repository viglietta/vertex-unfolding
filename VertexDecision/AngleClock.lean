import VertexDecision.AngleBits
import VertexDecision.Trial

namespace VertexDecision.DiskSection.Angle
open Flare Tilt Alg

def atQ (p : P3) (s : Alg.Q) (k : ℚ) : Alg.Q :=
  Q.read k*Q.read p.1 + (Q.read p.2.1-s*Q.read p.2.2)

def splitQ (q i : ℚ) : Alg.Q :=
  (Q.read 2*Q.read i-Q.read q-Q.read 1)/(Q.read 2*Q.read q) + Q.read 1/(Q.read 2*Q.read q)

def crossQ (p q : P3) (t : Alg.Q) : Alg.Q :=
  ((Q.read q.2.1-t*Q.read q.2.2)-(Q.read p.2.1-t*Q.read p.2.2))/(Q.read p.1-Q.read q.1)

theorem atQ_cost (p : P3) (q i k : ℚ) :
    (atQ p (splitQ q i) k).cost = 25 ∧ (atQ p (Q.read 0) k).cost = 9 := ⟨rfl,rfl⟩

variable {D : Type} [Fintype D] (m : ℚ) (u : D → Fin 3 → P3)

def eventQ (e : Entry D) :=
  crossQ (u e.1 e.2.2.1) (u e.2.1 e.2.2.2.1)
    (e.2.2.2.2.elim (Q.read 0) (fun i => splitQ (count D) (i.val+1)))

theorem eventQ_spec (e : Entry D) :
    (eventQ u e).val = event u e ∧ (eventQ u e).cost ≤ 47 := by
  rcases e with ⟨x,y,i,j,_|z⟩ <;> exact ⟨rfl,by exact Nat.le_of_ble_eq_true rfl⟩

def timingRow (k : ℚ) (i j : D) (a b : Fin 3) :=
  let t := splitQ (count D) (score u k i)
  let l := atQ (u i a) t k
  let r := atQ (u j b) t k
  (decide (l.val < r.val),l.cost+r.cost+1)

def timingBelow (k : ℚ) (i j : D) :=
  let l := atQ (u j 0) (Q.read 0) k
  let r := atQ (u i 0) (Q.read 0) k
  (decide (l.val < r.val),l.cost+r.cost+1)

theorem below_eq (k : ℚ) (i : D) :
    (Finset.univ.filter (fun j => (timingBelow u k i j).1)) = below u k i := by
  ext j
  simp only [Finset.mem_filter,below,timingBelow,decide_eq_true_eq]
  rfl

def clock [DecidableEq D] (k : ℚ) :=
  let tests := decide (120*m*count D*|k| ≤ 1 ∧
    (∀ i j, i ≠ j → score u k i+1 ≤ score u k j ∨ score u k j+1 ≤ score u k i) ∧
    ∀ i j, score u k i+1 ≤ score u k j → ∀ a b, (timingRow u k i j a b).1)
  let cost := 10 + ∑ i, (1 + ∑ j, ((timingBelow u k i j).2 + 10 +
    ∑ a, ∑ b, (timingRow u k i j a b).2))
  (tests,cost)

theorem clock_val [DecidableEq D] (k : ℚ) : (clock m u k).1 ↔ test m u k := by
  simp only [clock,decide_eq_true_eq,timingRow,test]
  rfl

theorem clock_cost [DecidableEq D] (k : ℚ) :
    (clock m u k).2 = 10 + Fintype.card D*(1+Fintype.card D*488) := by
  have x (i j : D) : (timingBelow u k i j).2 = 19 := rfl
  have y (i j : D) (a b : Fin 3) : (timingRow u k i j a b).2 = 51 := rfl
  simp [clock,x,y]

end VertexDecision.DiskSection.Angle

namespace VertexDecision.DiskSection.Angle
open Tilt

variable {D : Type} [Fintype D] [DecidableEq D] (m : ℚ) (u : D → Fin 3 → P3)

def eventLimit (d : ℕ) := d*(d*(3*(3*(d+1+1)))) + 1 + 1

def setup (u : D → Fin 3 → P3) (m : ℚ) :=
  let xs := events m u
  let n := Fintype.card (Entry D) + 1 + 1
  let c := 2*xs.card
  12 + ∑ e : Entry D, (eventQ u e).cost +
    n*n + (∑ _x ∈ xs, (2*xs.card+3)) + c*c

def spent :=
  setup u m + (∑ k ∈ samples (events m u), ((clock m u k).2 + 1)) +
    Fintype.card D*(19*Fintype.card D+1)

def timed :=
  let good := (samples (events m u)).filter fun k => (clock m u k).1
  let k := if h : good.Nonempty then good.min' h else 0
  let a (i : D) := (((Finset.univ.filter fun j => (timingBelow u k i j).1).card:ℚ)+1)
  (a,spent m u)

theorem timed_eq : (timed m u).1 = assign m u := by
  have eq : ((samples (events m u)).filter fun k => (clock m u k).1) = feasible m u := by
    ext k
    simp [feasible,clock_val]
  simp only [timed,eq,below_eq]
  rfl

def budget (d : ℕ) :=
  let n := eventLimit d
  12 + n*47 + n*n + n*(2*n+3) + 2*n*(2*n) +
    2*n*(10+d*(1+d*488)+1) + d*(19*d+1)

omit [DecidableEq D] in
theorem cap : (events m u).card ≤ eventLimit (Fintype.card D) := by
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  apply Finset.card_image_le.trans
  rw [Finset.card_univ]
  simp [Entry,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]

theorem timed_bound : (timed m u).2 ≤ budget (Fintype.card D) := by
  let n := eventLimit (Fintype.card D)
  have h : (events m u).card ≤ n := cap m u
  have x : Fintype.card (Entry D) + 1 + 1 = n := by simp [n,eventLimit,Entry]
  have y : (∑ e : Entry D, (eventQ u e).cost) ≤ n*47 := by
    refine (Finset.sum_le_sum (fun e _ => (eventQ_spec u e).2)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    omega
  have t : (samples (events m u)).card ≤ 2*n := trial_count m u
  change spent m u ≤ _
  simp only [spent,setup,x,clock_cost,Finset.sum_const,smul_eq_mul,budget]
  unfold n at *
  gcongr

end VertexDecision.DiskSection.Angle
