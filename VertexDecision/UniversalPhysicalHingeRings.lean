import VertexDecision.UniversalPhysicalHingeMount

noncomputable section
namespace VertexDecision.Universal.PhysicalHinge
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (Member rate read unit)
open Ten Ten.Contact Ten.End
open Lock

variable {d δ s h : ℝ} {p b o l r : V2} {u : ℤ}

open Lock.Plate (Perimeter StrictSide Three Trail corners)

variable {n : ℕ} [NeZero n] {f : Fin n → V2}

def cycle {m : ℕ} (f : Fin m → V2) := (List.finRange m).map f

theorem occurs {m : ℕ} (g : Fin m → V2) :
    Lock.Plate.corners (cycle g) = Set.range g := by
  ext x
  simp [cycle,Lock.Plate.corners]

theorem triple (c : End.Strict f) (j : Fin n) (v : 0 ≠ j) (u : 0+1 ≠ j) :
    Three (Lock.Plate.corners (cycle f)) := by
  have a := c.injective.ne v
  have b := c.injective.ne u
  have w := c.turns 0 j v u
  have g : f 0 ≠ f (0+1) := by
    intro e
    rw [← e,sub_self] at w
    simp [Plane.det] at w
  rw [occurs]
  intro x y
  by_contra! bad
  have t (i) : f i = x ∨ f i = y := or_iff_not_imp_left.mpr (bad _ (Set.mem_range_self i))
  have := t 0
  have := t (0+1)
  have := t j
  grind

theorem adjacent (c : End.Strict f) (j : Fin n) :
    StrictSide (Lock.Plate.corners (cycle f)) (f j) (f (j+1)) := by
  rw [occurs]
  rintro _ ⟨i,rfl⟩
  by_cases a : j = i
  · exact .inl (congrArg f a.symm)
  by_cases b : j+1 = i
  · exact .inr (.inl (congrArg f b.symm))
  exact .inr (.inr (c.turns j i a b))

theorem seven {g : Fin 7 → V2} (c : End.Strict g) : Perimeter (cycle g) :=
  ⟨triple c 2 (by decide) (by decide),g 0,rfl,adjacent c 0,adjacent c 1,adjacent c 2,
    adjacent c 3,adjacent c 4,adjacent c 5,adjacent c 6,trivial⟩

theorem nine {g : Fin 9 → V2} (c : End.Strict g) : Perimeter (cycle g) :=
  ⟨triple c 2 (by decide) (by decide),g 0,rfl,adjacent c 0,adjacent c 1,adjacent c 2,
    adjacent c 3,adjacent c 4,adjacent c 5,adjacent c 6,adjacent c 7,adjacent c 8,trivial⟩

theorem ten {g : Fin 10 → V2} (c : End.Strict g) : Perimeter (cycle g) :=
  ⟨triple c 2 (by decide) (by decide),g 0,rfl,adjacent c 0,adjacent c 1,adjacent c 2,
    adjacent c 3,adjacent c 4,adjacent c 5,adjacent c 6,adjacent c 7,adjacent c 8,adjacent c 9,trivial⟩

theorem take_map {P : List V2} (c : Perimeter P) (g : V2 → V2) {a : ℝ} (pos : 0 < a)
    (scale : ∀ x y z, Lock.det (g y-g x) (g z-g x) = a*Lock.det (y-x) (z-x)) :
    Perimeter (P.map g) := by
  have inj : Function.Injective g := by
    intro x y h
    have w := scale x y (x+perp (y-x))
    rw [h,sub_self,add_sub_cancel_left] at w
    have q : Lock.det (y-x) (perp (y-x)) = 0 :=
      (mul_eq_zero.mp (w.symm.trans (by simp [Lock.det]))).resolve_left pos.ne'
    simp [Lock.det,perp] at q
    ext <;> nlinarith [sq_nonneg (y.1-x.1),sq_nonneg (y.2-x.2)]
  obtain ⟨v,x,r,t⟩ := c
  constructor
  · intro x y
    obtain ⟨z,hz,u,w⟩ := v (Function.invFun g x) (Function.invFun g y)
    refine ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,?_,?_⟩
    · rintro rfl
      exact u (Function.leftInverse_invFun inj z).symm
    rintro rfl
    exact w (Function.leftInverse_invFun inj z).symm
  refine ⟨g x,by simp [r],Trail.map _ ?_ t⟩
  intro x y e z hz
  obtain ⟨z,kz,rfl⟩ := List.mem_map.mp hz
  rcases e z kz with rfl|rfl|i
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr ((mul_pos pos i).trans_eq (scale _ _ _).symm))

end VertexDecision.Universal.PhysicalHinge
