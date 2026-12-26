import VertexDecision.SlotMeter

namespace VertexDecision.Cap.Patch.Select.Meter
open DiskSection.Alg

def fraction (t : Cut) := (Q.read t.i.val+Q.read 1)/(Q.read t.n+Q.read 1)
def blend (p q r : Q) := (Q.read 1-r)*p+r*q

def candidate (x y : ℚ) (t : Cut) := blend (Q.read x) (Q.read y) (fraction t)

theorem candidate_ok (x y : ℚ) (t : Cut) :
    (candidate x y t).val = lerp x y t ∧ (candidate x y t).cost = 21 := ⟨rfl,rfl⟩

abbrev SpaceQ := Q × Q × Q
def avg (p q : SpaceQ) (r : Q) : SpaceQ :=
  (blend p.1 q.1 r,blend p.2.1 q.2.1 r,blend p.2.2 q.2.2 r)

theorem avg_ok (p q : SpaceQ) (r : Q) :
    output (avg p q r) = average (output p) (output q) r.val ∧
    expense (avg p q r) = expense p+expense q+6*r.cost+15 := by
  refine ⟨rfl,?_⟩
  simp only [avg,blend,expense,add_cost,mul_cost,sub_cost,read_cost]
  omega

variable (g : PatchUnit)

def apex :=
  let p := avg (avg (DiskSection.Alg.read g.base.a) (DiskSection.Alg.read g.base.b) (fraction g.script.side))
    (DiskSection.Alg.read g.base.c) (fraction g.script.toward)
  (p.1,p.2.1,Q.read g.z)

theorem apex_ok : output (apex g) = g.apex ∧ expense (apex g) ≤ 100 :=
  ⟨rfl,Nat.le_of_ble_eq_true rfl⟩

def left := avg (apex g) (DiskSection.Alg.read g.base.a) (fraction g.script.u)
def right := avg (apex g) (DiskSection.Alg.read g.base.b) (fraction g.script.v)
def next (t : Cut) := if g.mixed then Q.read g.r else fraction t
def lower := avg (apex g) (DiskSection.Alg.read g.base.c) (next g g.script.w)

def raw : Knot → SpaceQ
  | .inl 0 => DiskSection.Alg.read g.base.a
  | .inl 1 => DiskSection.Alg.read g.base.b
  | .inl 2 => DiskSection.Alg.read g.base.c
  | .inr 0 => avg (lower g) (left g) (fraction g.script.x)
  | .inr 1 => left g
  | .inr 2 => avg (lower g) (DiskSection.Alg.read g.base.c) (next g g.script.z)
  | .inr 3 => right g
  | .inr 4 => avg (lower g) (right g) (fraction g.script.y)

theorem raw_ok (i : Knot) : output (raw g i) = g.raw i ∧ expense (raw g i) ≤ 400 := by
  rcases i with j|m
  · rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl <;>
      exact ⟨rfl,Nat.le_of_ble_eq_true rfl⟩
  rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) m with rfl|rfl|rfl|rfl|rfl <;>
    cases e : g.mixed <;>
    simp only [raw,left,right,lower,next,PatchUnit.raw,PatchUnit.lower,e,Bool.false_eq_true,↓reduceIte] <;>
    exact ⟨rfl,Nat.le_of_ble_eq_true rfl⟩

def clip (depth : ℚ) (m : Row) (i : Fin 3) :=
  let f := if g.mixed ∧ m = 2 ∧ i = 0 then g.r else 1
  avg (raw g (.inr m)) (raw g (ray m i)) (Q.read f*Q.read depth)

theorem clip_ok (depth : ℚ) (m : Row) (i : Fin 3) :
    output (clip g depth m i) = g.clip depth m i ∧ expense (clip g depth m i) ≤ 833 := by
  unfold clip
  obtain ⟨t,w⟩ := raw_ok g (.inr m)
  obtain ⟨u,v⟩ := raw_ok g (ray m i)
  dsimp only
  rw [(avg_ok _ _ _).1,t,u,(avg_ok _ _ _).2,mul_cost,read_cost,read_cost]
  exact ⟨rfl,by omega⟩

end VertexDecision.Cap.Patch.Select.Meter
