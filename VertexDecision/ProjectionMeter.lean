import VertexDecision.HeaderClock

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Patch Cap.Patch.Select

variable {U K R : Type} [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (es : List K) (M : R → Tilt.P2) (F : U → Tilt.P2)
    (names : Plates.Belt R ≃ Fin (4*Fintype.card R))
    (d : ℚ)

def projectClock :=
  let p := projectionClock A es M F d
  let f : Dyadic.Layout R (4*Fintype.card R) :=
    ⟨fun i => Tilt.project (p i).1,fun i => (p i).1.2.2,A.along,A.along.symm,
      fun i => A.along.symm (hop A es i),advance A es,names⟩
  let base := fun v : A.Bottom => Tilt.compress d (p v.val).1
  ((f,base),∑ i, ((p i).2 + (2*es.length+40)))

theorem projectClock_eq :
    (projectClock A es M F names d).1 =
      (gridAt A es M F names d,
      fun v : A.Bottom => Tilt.compress d (projection A es M F d v.val)) := by
  simp only [projectClock,projectionClock_eq,gridAt]

theorem projectClock_le :
    (projectClock A es M F names d).2 ≤
      Fintype.card R*(projectionBudget (Fintype.card K) es.length+(2*es.length+40)) := by
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => Nat.add_le_add_right
    (projectionClock_le A es M F d x) (2*es.length+40))).trans (by simp)

def tickCost (N : ℕ) := ∑ i : Fin 5, (Meter.tick N i.val).cost

theorem tickCost_le (N : ℕ) : tickCost N ≤ 5*(2*(N+1)^5+3) :=
  (Finset.sum_le_sum (s:=Finset.univ) (fun i : Fin 5 => fun _ =>
    (Meter.tick_ok N i.val (by omega)).2)).trans (by simp)

def sampled (N i : ℕ) := (Meter.tick N i).val

theorem sampled_eq (N : ℕ) : sampled N = Sampling.rational N := by
  funext i
  exact (Meter.twice_ok _).1

def centerWork {V T P I : Type} {m : ℕ} (q : Recipe V T P I m) (b : ℕ) :=
  let atTile t := Meter.centerAt b (q.rank t)
    (q.low (q.base (0,t))) (q.low (q.base (1,t))) (q.low (q.base (2,t)))
  (q.tiles.map fun t => (atTile t).2).sum

theorem centerWork_le {V T P I : Type} {m : ℕ} (q : Recipe V T P I m) (b : ℕ) :
    centerWork q b ≤ q.tiles.length*(768*b+950) := by
  let atTile t := Meter.centerAt b (q.rank t)
    (q.low (q.base (0,t))) (q.low (q.base (1,t))) (q.low (q.base (2,t)))
  have e (l : List T) : (l.map fun t => (atTile t).2).sum ≤ l.length*(768*b+950) := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (Meter.centerAt_ok _ _ _ _ _).2
  exact e q.tiles

end VertexDecision.Scan
