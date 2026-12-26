import VertexDecision.FirstOrbit

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Plates

variable {U K R : Type} [DecidableEq U] [DecidableEq R] [Fintype R]
  (A : Pins U K R) (es : List K) (all : ∀ i, i ∈ es)

def gate (z : Token R) : Fin 6 := if z.2 = 0 ∨ z.2 = 4 then 0 else 1

def accepts (z : Token R) (x : R) : Bool :=
  if gate z = 0 then decide (A.owner x = A.owner z.1)
  else decide (A.along x = A.along z.1 ∨ swap A es (A.along x) = A.along z.1)

def hub (z : Token R) : Token R :=
  (firstHit (hop A es) (accepts A es z) A.root (Fintype.card R),gate z)

include all
omit [Fintype R] [DecidableEq U] in
theorem point_same (x y : R) : x = y ∨ swap A es x = y ↔ A.point x = A.point y := by
  rw [swap_eq A es all]
  constructor
  · rintro (rfl|rfl)
    · rfl
    exact (A.plates.swap_point _).symm
  intro e
  by_cases h : x = y
  · exact .inl h
  exact .inr (A.plates.flip h e)

omit [Fintype R] in
theorem accepts_iff (z : Token R) (x : R) :
    accepts A es z x ↔ A.plates.loc (x,gate z) = A.plates.loc z := by
  rcases z with ⟨y,i⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [accepts,gate,loc]
  all_goals first | rfl | exact (by rw [← A.along.apply_eq_iff_eq (x:=x)]; exact point_same A es all (A.along x) (A.along y))

omit all [Fintype R] [DecidableEq U] [DecidableEq R] in
theorem probe_gate (z : Token R) (n : ℕ) : A.plates.probe (A.plates.loc z) n =
    (A.plates.hop^[n] A.root,gate z) := by
  rcases z with ⟨y,i⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

omit [DecidableEq U] [DecidableEq R] all in
theorem primary_first {B : Type} (D : Plates U K B R) (full : Function.Surjective D.point)
    (z : Token R) : ∃ n, D.primary full (D.loc z) =
    D.probe (D.loc z) n ∧ D.loc (D.probe (D.loc z) n) = D.loc z ∧
      ∀ i < n, D.loc (D.probe (D.loc z) i) ≠ D.loc z := by
  classical
  let p := D.probe_hits full (D.loc z)
  rw [Plates.primary,dite_eq_left p]
  exact ⟨_,rfl,Nat.find_spec p,fun _ h => Nat.find_min p h⟩

theorem hub_eq (z : Token R) : hub A es z = (A.plates.subdivision A.visible).hub z := by
  obtain ⟨n,q,k,l⟩ := primary_first A.plates A.visible z
  have t : accepts A es z (A.plates.hop^[n] A.root) := by
    rw [accepts_iff A es all,← probe_gate]
    exact k
  have e (i) (h : i < n) : ¬accepts A es z (A.plates.hop^[i] A.root) := by
    rw [accepts_iff A es all,← probe_gate]
    exact l i h
  have g := first_correct A.plates.hop (accepts A es z) A.root n t e
  change hub A es z = A.plates.primary A.visible (A.plates.loc z)
  rw [hub,hop_eq A es all,g,q,probe_gate]

end VertexDecision.Scan
