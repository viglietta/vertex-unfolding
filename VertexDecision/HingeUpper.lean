import VertexDecision.HingeMembership

namespace VertexDecision.ETR.Hinge
open Flare Rim

variable {F V : Type}

def varCount (n v : ℕ) := 2*n*v + n + 3*n^2 + v*n^2

theorem count [Fintype F] [Fintype V] :
    Fintype.card (Labels F V) = varCount (Fintype.card F) (Fintype.card V) := by
  change Fintype.card (Names F V ⊕ V × F × F) = _
  rw [Fintype.card_sum,vars,Fintype.card_prod,Fintype.card_prod]
  unfold varCount
  ring

variable [DecidableEq F] [DecidableEq V]
    (fs : List F) (vs : F → List V) (pos : V → Point) (root : F)
    (tab : Table F V) (m : ℕ)

def rootedSize (n m : ℕ) := ((16*m+6)*n+4)*n+1

def checksSize (n m : ℕ) := ((((10*n+2)*n+2)*n+2)*m+2)*n+1

def totalSize (n m : ℕ) := budget n m + rootedSize n m + checksSize n m + 2

omit [DecidableEq F] [DecidableEq V] in
theorem size_branch (xs : List V) (h f : F) : (branch xs h f).size ≤ 16*xs.length+5 := by
  have k := size_some xs (tie h f) 15 (fun _ => le_rfl)
  change 3 + (someOf xs (tie h f)).size + 1 ≤ _
  omega

theorem size_rooted (arity : ∀ f, (vs f).length ≤ m) :
    (rooted fs vs root).size ≤ rootedSize fs.length m := by
  apply size_all _ _ ((16*m+6)*fs.length+3)
  intro f
  have p := size_some fs (fun h => branch ((vs f).filter (fun i => decide (i ∈ vs h))) h f)
    (16*m+5) (fun h => (size_branch _ h f).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ ((List.length_filter_le _ _).trans (arity f))) 5))
  change _ ≤ (16*m+6)*fs.length+1 at p
  simp only [Formula.size]
  omega

omit [DecidableEq V] in
theorem size_checks (arity : ∀ f, (vs f).length ≤ m) :
    (checks fs vs tab).size ≤ checksSize fs.length m := by
  let n := fs.length
  apply size_all _ _ ((((10*n+2)*n+2)*n+2)*m+1)
  intro f
  refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left (((10*n+2)*n+2)*n+2)
    (arity f)) 1)
  apply size_all _ _ (((10*n+2)*n+2)*n+1)
  intro i
  apply size_all _ _ ((10*n+2)*n+1)
  intro h
  apply size_all _ _ (10*n+1)
  intro a
  apply size_all _ _ 9
  exact fun _ => le_rfl

theorem size_build (arity : ∀ f, (vs f).length ≤ m) :
    (build fs vs pos root tab).size ≤ totalSize fs.length m := by
  have c := size_compile fs vs pos root m arity
  have r := size_rooted fs vs root m arity
  have e := size_checks fs vs tab m arity
  rw [build,Formula.size,Formula.size,((compile fs vs pos root).mapVars_preserve _ 0).1]
  unfold totalSize
  omega

omit [DecidableEq F] [DecidableEq V] in
theorem quad_branch {n : ℕ} (xs : List V) (h f : F) : (branch xs h f).quadratic n := by
  refine ⟨?_,quad_some ?_⟩
  · simp [Term.mapVars,rnk,Formula.quadratic,Term.degree,Term.bounded]
  intro i
  simp [tie,mark,xy,Term.mapVars,Formula.quadratic,Term.degree,Term.bounded]

theorem degree {l : ℕ} (bound : CoordBound pos l) :
    (build fs vs pos root tab).quadratic (2*l+4) := by
  refine ⟨((Formula.mapVars_preserve Sum.inl _ _).2).mpr
    (quad_compile fs vs pos root bound),?_,?_⟩
  · exact quad_all (fun _ => ⟨True.intro,quad_some (fun _ => quad_branch _ _ _)⟩)
  · refine quad_all (fun f => quad_all (fun i => quad_all (fun h =>
      quad_all (fun a => quad_all (fun b => ?_)))))
    simp [block,mark,Formula.quadratic,Term.degree,Term.bounded]

theorem upper [Fintype F] [Fintype V] {l : ℕ} {face : F → V3 → Prop} {adj : V → V → Prop}
    (sphere : PolyhedralSphere face (spatial ∘ pos) (uses vs) adj)
    (full : ∀ f, f ∈ fs) (arity : ∀ f, (vs f).length ≤ m)
    (coords : CoordBound pos l) (good : Faithful (uses vs) adj tab) :
    (build fs vs pos root tab).size ≤ totalSize fs.length m ∧
    (build fs vs pos root tab).quadratic (2*l+4) ∧
    ((∃ w, (build fs vs pos root tab).eval w) ↔ Opens (spatial ∘ pos) (uses vs) adj) :=
  ⟨size_build fs vs pos root tab m arity,degree fs vs pos root tab coords,
    correct fs vs pos root full good sphere.distinct⟩

end VertexDecision.ETR.Hinge
