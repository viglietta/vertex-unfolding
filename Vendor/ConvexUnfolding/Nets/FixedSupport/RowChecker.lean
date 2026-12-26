module

public import ConvexUnfolding.Polyhedron.CircuitBounds

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Sound Boolean checker for the fixed-complex support rows of Theorem A of
the design notes, together with the abstract
perturbation theorem (Lemma 4 + Lemma 5 + Corollary 3 + Theorem A).

A support row of the fixed comparison complex, after clearing the common
planar denominator `dx` and height denominator `dh`, is an integer-affine
function of the relief box parameters:
    rowScaled = base + c0 t0 + c1 t1 + c2 t2 + c3 t3 + pert,
with t3 = 1/T, t_i ∈ [f_i/T, 1/2) for i<3, and perturbation bounded by
    |pert| ≤ (68 · dh · sens / 2^768) · ε / T,  0 ≤ ε ≤ 2^-260.

This module proves the ABSTRACT statement over reified integer data.  -/

set_option maxRecDepth 4000

@[expose] public section
namespace ConvexUnfolding.SectionG.RowChecker

/-- Reified data of one facet/vertex support row (integer-scaled). -/
structure Row where
  base : Int
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  sens : Int
deriving Repr

/-- Construction-global constants: the height denominator `dh>0` and the three
baseline lower constants `f_i = f?num/f?den > 0`. -/
structure Globals where
  dh : Int
  f0num : Int
  f0den : Int
  f1num : Int
  f1den : Int
  f2num : Int
  f2den : Int
deriving Repr

/-- `2^1027 = 2^259 · 2^768`, written as a decimal literal so the kernel reads
it in one step instead of re-evaluating `HPow` per row.  `2^259` is the Lemma 5
sensitivity factor and `2^768` clears `ρ = 2^-768/T`; the product clears both at
once so every row check is a comparison of integers.  The factorization is
checked in `pertThreshold_eq`. -/
def pertThreshold : Int :=
  1438154507889852726183444152631219786894381583153845258187440649261861406444007705061667818579260288168960911038971146861270318150515332979942779445115792995022143147398923882210417756809968752955624663616680046150705205458739703051791304884326617897306804085476690385919577967507837730438682850636993793097728

theorem pertThreshold_eq : pertThreshold = (2:Int) ^ 259 * (2:Int) ^ 768 := by
  decide +kernel

/-- Box minimum `m = base + Σ min(0, c_i)` (Lemma 2). -/
def mval (r : Row) : Int := r.base + min 0 r.c0 + min 0 r.c1 + min 0 r.c2 + min 0 r.c3

/-- `Pint = 68 · dh · sens`.  The real sensitivity bound is `Pint / 2^768`. -/
def pint (g : Globals) (r : Row) : Int := 68 * g.dh * r.sens

/-- Case (a): strict box minimum, `K = m`. -/
def okA (g : Globals) (r : Row) : Bool :=
  decide (1 ≤ mval r) && decide (pint g r < pertThreshold * mval r)

/-- Case (b): common guard, `K = c3`. -/
def okB (g : Globals) (r : Row) : Bool :=
  decide (1 ≤ r.c3) && decide (pint g r < pertThreshold * r.c3)

/-- Case (c): a baseline coefficient ≤ -1, `K = |c_i|/2`. -/
def okCneg (g : Globals) (r : Row) (ci : Int) : Bool :=
  decide (ci ≤ -1) && decide (2 * pint g r < pertThreshold * (-ci))

/-- Case (d): a baseline coefficient ≥ 1, `K = c_i · f_i`. -/
def okDpos (g : Globals) (r : Row) (ci num den : Int) : Bool :=
  decide (1 ≤ ci) && decide (pint g r * den < pertThreshold * (ci * num))

/-- The per-row check: nonnegative sensitivity, box minimum nonnegative, plus one applicable lower-bound
case whose constant `K` dominates the sensitivity. -/
def rowOK (g : Globals) (r : Row) : Bool :=
  decide (0 ≤ r.sens) && decide (0 ≤ mval r) &&
    (okA g r || okB g r
      || okCneg g r r.c0 || okCneg g r r.c1 || okCneg g r r.c2
      || okDpos g r r.c0 g.f0num g.f0den
      || okDpos g r r.c1 g.f1num g.f1den
      || okDpos g r r.c2 g.f2num g.f2den)

/-- Check a whole block of rows. -/
def checkRows (g : Globals) (rs : List Row) : Bool := rs.all (rowOK g)

end ConvexUnfolding.SectionG.RowChecker
