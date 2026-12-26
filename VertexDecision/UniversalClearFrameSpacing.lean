import VertexDecision.UniversalClearFrameRail

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open VertexDecision.Universal.Wire (Sheet route)
variable {h : 0 < u} {M : Sheet u h Q → Motion} {D : Design Q s}

open VertexDecision.Universal.Wire (Frame)

variable {c d : V2} {S T : Set V2} {g k t : Pt}

theorem point_spacing {a : ℤ} (e : ¬ near a g k) :
    (a:ℝ) ≤ dist (realPt g) (realPt k) := by
  by_contra! d
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at d
  simp only [realPt] at d
  exact e ⟨by exact_mod_cast d.1,by exact_mod_cast d.2⟩

theorem tile_spacing (e : g ≠ k) : 2 ≤ dist (center g) (center k) := by
  have w : ¬ near 1 g k := by
    intro a
    simp only [near,abs_eq_max_neg] at a
    exact e (Prod.ext (by omega) (by omega))
  simpa using spacing w

theorem rail_spacing (e : g ≠ k) : 1 ≤ dist (realPt g) (realPt k) := by
  have w : ¬ near 1 g k := by
    intro a
    simp only [near,abs_eq_max_neg] at a
    exact e (Prod.ext (by omega) (by omega))
  simpa using point_spacing w

theorem mixed_spacing (w : step g k) (a : t ≠ g) (b : t ≠ k) :
    2 ≤ dist (center t) (realPt (g+k)) := by
  have d : ¬ near 2 (t+t) (g+k) := by
    simp only [step,near,Prod.fst_add,Prod.snd_add,abs_eq_max_neg,Ne,Prod.ext_iff] at w a b ⊢
    omega
  rw [show center t = realPt (t+t) by ext <;> simp [center,realPt,two_mul]]
  simpa using point_spacing d

theorem Box.gap (a : Box c r S) (b : Box d s T)
    (k : r+s+23/100 ≤ dist c d) {x y : V2} (hx : x ∈ convexHull ℝ S)
    (hy : y ∈ convexHull ℝ T) : 23/100 ≤ dist x y := by
  have l := a.hull x hx
  rw [dist_comm] at l
  linarith only [l,b.hull y hy,dist_triangle4 c x y d,k]

theorem Transport.tiles (tr : Transport D M) (b : Bounded D (1/100)) (v : Block Q) :
    Box (center (Block.cell v)) (7/8+1/100) (sheetArea M (.inl (Block.face u h v))) :=
  (tr.diamond v).box.transfer (drift (b _ (owner_used _))) le_rfl

theorem Transport.rails (tr : Transport D M) (b : Bounded D (1/100)) (e : Rail u h Q) :
    Box (realPt (Rail.start e + Rail.stop e)) (1/8+1/100) (sheetArea M (.inl (Rail.face e))) :=
  (tr.rail e).transfer (drift (b _ (owner_used _))) le_rfl

def Wide (M : Sheet u h Q → Motion) (i j : Frame u h Q) :=
  ∀ ⦃x y⦄, x ∈ convexHull ℝ (sheetArea M (.inl i)) →
    y ∈ convexHull ℝ (sheetArea M (.inl j)) → 23/100 ≤ dist x y

theorem Wide.symm {i j : Frame u h Q} (a : Wide M i j) : Wide M j i :=
  fun _ _ l r => (a r l).trans_eq (dist_comm _ _)

theorem Wide.clear {i j : Frame u h Q} (a : Wide M i j) :
    Disjoint (convexHull ℝ (sheetArea M (.inl i))) (convexHull ℝ (sheetArea M (.inl j))) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have g := a hi hj
  norm_num at g

theorem Transport.blocks_apart (tr : Transport D M) (b : Bounded D (1/100)) (v w : Block Q)
    (d : Block.face u h v ≠ Block.face u h w) :
    Wide M (Block.face u h v) (Block.face u h w) :=
  fun _ _ a c => (tr.tiles b v).gap (tr.tiles b w) ((le_of_eq (by norm_num)).trans
    (tile_spacing (fun e => d (congrArg _ (Block.injective e))))) a c

theorem Transport.rails_apart (tr : Transport D M) (b : Bounded D (1/100)) (e f : Rail u h Q)
    (d : Rail.face e ≠ Rail.face f) : Wide M (Rail.face e) (Rail.face f) :=
  fun _ _ a c => (tr.rails b e).gap (tr.rails b f) (le_trans (by norm_num)
    (rail_spacing (fun eq => d (congrArg _ (Rail.middle eq))))) a c

theorem Transport.other_rail (tr : Transport D M) (b : Bounded D (1/100))
    (v : Block Q) (e : Rail u h Q)
    (l : Block.cell v ≠ Rail.start e) (r : Block.cell v ≠ Rail.stop e) :
    Wide M (Block.face u h v) (Rail.face e) :=
  fun _ _ a c => (tr.tiles b v).gap (tr.rails b e) (le_trans (by norm_num)
    (mixed_spacing (Rail.adj e) l r)) a c

end VertexDecision.Universal.Distance
