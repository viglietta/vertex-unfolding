import VertexDecision.RoofProbes
import VertexDecision.TrialPrinter

namespace VertexDecision.Cap.Patch.Select.Meter
open DiskSection.Alg

def twice (k : ℕ) := Q.read 1 / tower k

theorem twice_ok (k : ℕ) :
    (twice k).val = ((2:ℚ)^k)⁻¹ ∧ (twice k).cost = 2*k+3 := by
  have t : (tower k).val = (2:ℚ)^k := by
    exact_mod_cast tower_val k
  constructor
  · change (1:ℚ)/(tower k).val = _
    rw [t,one_div]
  change 1+(tower k).cost+1 = _
  rw [tower_cost]
  omega

def tick (N i : ℕ) := twice ((N+1)^(i+1))

theorem tick_ok (N i : ℕ) (h : i ≤ 4) :
    (tick N i).val = Sampling.rational N i ∧ (tick N i).cost ≤ 2*(N+1)^5+3 :=
  ⟨(twice_ok _).1,(twice_ok _).2.trans_le (by gcongr;omega)⟩

abbrev Pair := Q × Q

def out (a : Pair) : Point := (a.1.val,a.2.val)
def fee (a : Pair) := a.1.cost+a.2.cost
def sub (a b : Point) : Pair :=
  (Q.read a.1-Q.read b.1,Q.read a.2-Q.read b.2)

def prod (a b : Pair) := a.1*b.1+a.2*b.2

def middle (a b c : Point) :=
  let u := sub b a
  let v := sub c a
  let t := prod u v / prod u u
  (Q.read ((2:ℚ)⁻¹) * (Q.read c.1+(Q.read a.1 + t*u.1)),
   Q.read ((2:ℚ)⁻¹) * (Q.read c.2+(Q.read a.2 + t*u.2)))

theorem middle_ok (a b c : Point) :
    out (middle a b c) = center a b c ∧ fee (middle a b c) ≤ 100 :=
  ⟨rfl,Nat.le_of_ble_eq_true rfl⟩

def best (a b c : Point) :=
  let x := prod (sub b a) (sub b a)
  let y := prod (sub c a) (sub c a)
  let z := prod (sub c b) (sub c b)
  let f := if y.val ≤ x.val then
    if z.val ≤ x.val then middle a b c else middle b c a
    else if z.val ≤ y.val then middle c a b else middle b c a
  (out f,x.cost+y.cost+z.cost+2+fee f)

theorem best_ok (a b c : Point) :
    (best a b c).1 = balanced a b c ∧ (best a b c).2 ≤ 147 := by
  have e (a b : Point) : (prod (sub b a) (sub b a)).val = dist a b := rfl
  have t (a b : Point) : (prod (sub b a) (sub b a)).cost = 15 := rfl
  unfold best
  simp only [e,t]
  unfold balanced
  split <;> split <;> exact ⟨rfl,Nat.le_of_ble_eq_true rfl⟩

def centerAt {m : ℕ} (n : ℕ) (i : Fin m) (a b c : Point) :=
  let d := best a b c
  let f := (Q.read i.val+Q.read 1)/(Q.read m+Q.read 1)
  let x := Q.read d.1.1+f*twice (2*(8*(24*(n+1))+5))
  ((x.val,d.1.2),x.cost+d.2)

theorem centerAt_ok {m : ℕ} (n : ℕ) (i : Fin m) (a b c : Point) :
    (centerAt n i a b c).1 = chooseCenter n i a b c ∧
    (centerAt n i a b c).2 ≤ 768*n+950 := by
  let l := best a b c
  let j := 2*(8*(24*(n+1))+5)
  have e := best_ok a b c
  constructor
  · change (l.1.1 + (i.val+1:ℚ)/(m+1) * (twice j).val,l.1.2) = _
    rw [(twice_ok j).1,chooseCenter,← e.1]
    rfl
  change 1+(7+(twice j).cost+1)+1+(best a b c).2 ≤ _
  rw [(twice_ok j).2]
  unfold j
  omega

end VertexDecision.Cap.Patch.Select.Meter
