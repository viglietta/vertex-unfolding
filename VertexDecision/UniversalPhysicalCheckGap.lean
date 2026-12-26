import VertexDecision.UniversalPhysicalCheckFront

noncomputable section
namespace VertexDecision.Universal.PhysicalCheck
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit)
open Ten Ten.Contact Ten.End
open Ten.World (Pose)
open PhysicalHinge (cycle occurs ten shift shift_view Direct shift_direct)
open UniversalWrite (Spread)

variable {d δ s j k ε : ℝ} {p q v w : V2} {u : ℤ} {z : Slot} {i : Fin 8}
    {t : Build.Test} {m n : ℕ} {Q : Fin m → Equation (Fin n)}

variable {D : Design Q (rate u)}

def normal (z : Slot) (i : Fin 8) (t : Build.Test) := inward z i - incline i t • transverseAxis z i

def slack (D : Design Q s) (z : Slot) (i : Fin 8) (t : Build.Test) :=
  dot2 (V z i - t.skew • U z i) (D.diff z - t.rise (s^4) • V z i)

def pose (D : Design Q s) (z : Slot) (i : Fin 8) (ε : ℝ) (b : Bool) :=
  shift (if b then D.pos z.right + ε • inward z i else D.pos z.left)

def face (d : ℝ) (D : Design Q (rate u)) (z : Slot) (i : Fin 8) (t : Build.Test) (ε : ℝ) (b : Bool) :=
  (pose D z i ε b).view '' marks d u z i t b

def start (D : Design Q s) (z : Slot) (i : Fin 8) := focus z i + D.pos z.left
def stop (D : Design Q s) (z : Slot) (i : Fin 8) (t : Build.Test) :=
  focus z i - t.rise (s^4) • inward z i + D.pos z.right

theorem oriented (D : Design Q s) (z : Slot) (i : Fin 8) (ε : ℝ) (b : Bool) :
    Direct (pose D z i ε b) := shift_direct _

theorem origin (D : Design Q (rate u)) (z : Slot) (i : Fin 8) (t : Build.Test) :
    face d D z i t ε false =
      compareAt d (rate u^2) (incline i t) 0 (start D z i) (transverseAxis z i) (inward z i) := by
  rw [face,actual]
  exact moved _ _ _ _ _ _ _ _

theorem target (D : Design Q (rate u)) (z : Slot) (i : Fin 8) (t : Build.Test) (ε : ℝ) :
    face d D z i t ε true =
      compareAt d (rate u^2) (incline i t) (t.rise (rate u^4))
        (stop D z i t + ε • inward z i) (-transverseAxis z i) (-inward z i) := by
  rw [face,actual,stop,add_assoc]
  exact moved _ _ _ _ _ _ _ _

theorem gap (D : Design Q s) (e : Build.code Q z i = some (.check t)) :
    dot2 (normal z i t) (stop D z i t - start D z i) = slack D z i t := by
  rw [slack,Supply.axial e,Supply.slope e]
  simp [normal,stop,start,Design.diff,dot2]
  ring

theorem projection (a : Range d (rate u^2)) (D : Design Q (rate u))
    (e : Build.code Q z i = some (.check t)) (ε : ℝ) :
    Separation (face d D z i t ε false) (face d D z i t ε true)
      (normal z i t) (slack D z i t + ε) := by
  rw [origin,target,← gap D e,normal,← add_gap (panel_axes z i)]
  exact score a (panel_axes z i) (Lattice.incline_bound i t) (Lattice.rise_bound u t) _ _

theorem separated (a : Range d (rate u^2)) (D : Design Q (rate u))
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) (small : 0 < ε) :
    Disjoint (convexHull ℝ (face d D z i t ε false))
      (convexHull ℝ (face d D z i t ε true)) :=
  (projection a D e ε).clear (add_pos_of_nonneg_of_pos (D.pass f e) small)

theorem spread (a : Range d (rate u^2)) (D : Design Q (rate u))
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) :
    Spread (face d D z i t 0 false) (face d D z i t 0 true) 0 (inward z i) := by
  rw [origin,target,zero_smul,add_zero]
  exact comparison_spread a (Lattice.incline_bound i t) (by simp; positivity)
    (Lattice.rise_bound u t) (panel_axes z i) (Supply.gap D f e)

theorem touching (a : Range d (rate u^2)) (b : Distance.Bounded D (1/100))
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t))
    (eq : slack D z i t = 0) :
    common (start D z i) (transverseAxis z i) (inward z i) (incline i t) ⊆
      convexHull ℝ (face d D z i t 0 false) ∩ convexHull ℝ (face d D z i t 0 true) := by
  rw [origin,target,zero_smul,add_zero]
  obtain ⟨l,r⟩ := endpoints f
  exact overlap a (panel_axes z i) (Lattice.rise_bound u t)
    (small_component (panel_axes z i) (b _ l) (b _ r)) ((gap D e).trans eq)

theorem disjoint_iff (a : Range d (rate u^2)) (b : Distance.Bounded D (1/100))
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) :
    Disjoint (convexHull ℝ (face d D z i t 0 false)) (convexHull ℝ (face d D z i t 0 true)) ↔
    0 < slack D z i t := by
  constructor
  · intro h
    rcases (show 0 ≤ slack D z i t from D.pass f e).eq_or_lt with eq|gt
    · obtain ⟨x,y⟩ := touching a b f e eq.symm
        (show start D z i ∈ common _ _ _ _ from ⟨0,by norm_num,by simp⟩)
      exact (Set.disjoint_left.mp h x y).elim
    exact gt
  exact fun p => (projection a D e 0).clear (by rwa [add_zero])

end VertexDecision.Universal.PhysicalCheck
