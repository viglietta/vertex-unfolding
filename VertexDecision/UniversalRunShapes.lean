import VertexDecision.UniversalReadBuild
import VertexDecision.RationalTilt

namespace VertexDecision.Universal.Stock
open Flare Tilt Ten Connector

def large (L : ℚ) := (23/20-17/10/L)/(2*L+2)
def small (L : ℚ) := (37/20-11/10/L)/(L+2)
def slope (L : ℚ) (j : Bool) := if j then small L else large L

def lead (i : Fin 8) : P2 :=
  ((Narrow.model i).1/25000, ((Narrow.model i).2+1/50*Narrow.changeY i)/25000)

def shifted {n : ℕ} (M : Fin n → Shape.Data) (r : ℚ) (i : Fin n) : P2 :=
  ((M i).1/1000000000, ((M i).2.1+r*(M i).2.2)/1000000000)

def socket (L r q : ℚ) : Fin 10 → P2
  | 0 => (-2*L-1,-2*L*r-3/2*r)
  | 1 => (-2*L,-2*L*r)
  | 2 => (0,0)
  | 3 => (L,-L*q)
  | 4 => (L+1,-L*q-3/2*q)
  | 5 => (L+1,-5/2*L+L*q+3/2*q)
  | 6 => (L,-5/2*L+L*q)
  | 7 => (0,-5/2*L)
  | 8 => (-2*L,-5/2*L+2*L*r)
  | _ => (-2*L-1,-5/2*L+2*L*r+3/2*r)

def base (L : ℚ) := socket L (large L) (small L)

def endFace (L : ℚ) (j : Bool) (i : Fin 10) : P2 :=
  let p := base L i
  if j then (L-p.1,p.2+L*small L) else (p.1+2*L,p.2+2*L*large L)

def attachment (L : ℚ) (j : Bool) (m i : ℕ) : P2 :=
  if i = m+2 then (3,-2*slope L j)
  else if i = m+1 then (18749/6250,1/100)
  else (3,3/500)

def polygon (L : ℚ) (j : Bool) (m i : ℕ) : List P2 :=
  if i = m+3 then (List.finRange 10).map (endFace L j)
  else if i = m+2 then (List.finRange 8).map (shifted Shape.Vdata (slope L j))
  else if i = m+1 then (List.finRange 9).map (shifted Shape.Udata (slope L j))
  else (List.finRange 8).map lead

theorem large_real (L : ℚ) : (large L : ℝ) = long L := by
  simp [large,long]

theorem small_real (L : ℚ) : (small L : ℝ) = short L := by
  simp [small,short]

theorem slope_real (L : ℚ) (j : Bool) : (slope L j : ℝ) = World.key L j := by
  cases j <;> simp [slope,World.key,small_real,large_real]

theorem lead_real (i : Fin 8) : real2 (lead i) = Narrow.vertex (1/50) i := by
  simp [real2,lead,Narrow.vertex]

theorem shifted_real {n : ℕ} [NeZero n] (M : Fin n → Shape.Data) (L : ℚ) (j : Bool) (i : Fin n) :
    real2 (shifted M (slope L j) i) = Shape.point M (World.key L j) i := by
  simp [real2,shifted,slope_real,Shape.point]

theorem socket_real (L r q : ℚ) (i : Fin 10) :
    real2 (socket L r q i) = plate L r q i := by
  fin_cases i <;> simp [real2,socket,plate]

theorem base_real (L : ℚ) (i : Fin 10) :
    real2 (base L i) = plate L (long L) (short L) i := by
  rw [base,socket_real,large_real,small_real]

theorem end_real (L : ℚ) (j : Bool) (i : Fin 10) :
    real2 (endFace L j i) = localize L (long L) (short L) j i := by
  rw [localize,← base_real]
  cases j <;> simp [endFace,real2,small_real,large_real]

theorem pinned (L : ℚ) (j : Bool) (m i : ℕ) :
    real2 (attachment L j m i) = Ten.anchor (World.key L j) m i := by
  unfold attachment Ten.anchor
  split_ifs <;> simp [real2,slope_real]

theorem chart (L : ℚ) (j : Bool) (i : Fin 10) :
    World.chart j (if j then L else 2*(L:ℝ)) (World.key L j) (real2 (endFace L j i)) =
      real2 (base L i) := by
  rw [end_real,base_real]
  cases j <;> ext <;> simp [localize,World.chart,World.key,World.mirror,Narrow.signX]

theorem arities (L : ℚ) (j : Bool) (m i : ℕ) :
    (polygon L j m i).length = if i = m+3 then 10 else if i = m+1 then 9 else 8 := by
  unfold polygon
  split_ifs <;> simp
  omega

end VertexDecision.Universal.Stock

