import VertexDecision.OrbitHub

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Plates

variable {U K R : Type} [DecidableEq U] [DecidableEq R] [Fintype R]
  (A : Pins U K R) (es : List K) (all : ∀ i, i ∈ es)

def twin (x : R) := A.along.symm (hop A es x)

def forward : Token R → Token R
  | (x,0) => (x,4)
  | (x,4) => (A.along x,0)
  | (x,1) => (x,2)
  | (x,2) => (x,3)
  | (x,3) => (twin A es x,5)
  | (x,5) => (x,1)

def backward : Token R → Token R
  | (x,0) => (A.along.symm x,4)
  | (x,4) => (x,0)
  | (x,1) => (x,5)
  | (x,2) => (x,1)
  | (x,3) => (x,2)
  | (x,5) => (twin A es x,3)

def start : Token R → Belt R
  | (x,0) => (x,0)
  | (x,1) | (x,4) => (x,1)
  | (x,2) => (x,2)
  | (x,3) => (x,3)
  | (x,5) => (A.along x,0)

def tile (z : Token R) := decide (z ≠ hub A es z ∧ forward A es z ≠ hub A es z)

def base : Side A.Tile → Belt R
  | (0,c) => start A c.val
  | (1,c) => start A (forward A es c.val)
  | (2,c) => start A (hub A es c.val)

def forget (s : Side A.Tile) : Fin 3 × Token R := (s.1,s.2.val)

def lift (z : Token R) : Fin 3 × Token R :=
  if z = hub A es z then (2,forward A es z)
  else if forward A es z = hub A es z then (1,backward A es z)
  else (0,z)

def raw : Side A.Tile → Token R
  | (0,c) => c.val
  | (1,c) => forward A es c.val
  | (2,c) => backward A es c.val

def opposite (s : Side A.Tile) : Fin 3 × Token R :=
  let z := raw A es s
  if lift A es z = forget A s then lift A es (Plates.seam z)
  else if s.1 = 1 then (2,z) else (1,z)

omit [Fintype R] [DecidableEq U] [DecidableEq R] in
theorem start_eq (z : Token R) : start A z = A.plates.low z := by
  rcases z with ⟨x,i⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

include all
local notation "B" => A.plates.subdivision A.visible

omit [Fintype R] [DecidableEq U] in
theorem forward_eq (z : Token R) : forward A es z = A.plates.proceed z := by
  rcases z with ⟨x,i⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
  exact Prod.ext (congrArg A.along.symm (congrFun (hop_eq A es all) x)) rfl

omit [Fintype R] [DecidableEq U] in
theorem backward_eq (z : Token R) : backward A es z = A.plates.proceed.symm z := by
  rcases z with ⟨x,i⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
  exact Prod.ext (congrArg A.along.symm (congrFun (hop_eq A es all) x)) rfl

theorem tile_iff (z : Token R) : tile A es z ↔ (B).Live z := by
  rw [tile,decide_eq_true_eq,hub_eq A es all,forward_eq A es all]
  rfl

theorem base_eq (s : Side A.Tile) : base A es s = A.plan.base s := by
  rcases s with ⟨i,c⟩
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact start_eq _ _
  · rw [base,forward_eq A es all,start_eq];rfl
  rw [base,hub_eq A es all,start_eq];rfl

theorem lift_eq (z : Token R) : lift A es z = forget A ((B).lift z) := by
  have a : forward A es z = (B).next z := forward_eq A es all z
  have b : backward A es z = (B).next.symm z := backward_eq A es all z
  rw [lift,a,b,hub_eq A es all,Blocks.lift]
  split
  · rfl
  split <;> rfl

omit [Fintype R] [DecidableEq U] in
theorem raw_eq (s : Side A.Tile) : raw A es s = (B).raw s := by
  rcases s with ⟨i,c⟩
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · rfl
  · exact forward_eq A es all c.val
  exact backward_eq A es all c.val

omit all [Fintype R] [DecidableEq U] [DecidableEq R] in
theorem forget_inj : Function.Injective (forget A) := by
  intro x y e
  have h := congrArg Prod.fst e
  have k := congrArg Prod.snd e
  exact Prod.ext h (Subtype.ext k)

end VertexDecision.Scan
