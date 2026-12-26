import VertexDecision.UniversalDistrictBounds

noncomputable section
namespace VertexDecision.Universal.District
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate Member LeadsOf Address Parts endpiece)
open Distance (Routed Box Bounded near_iff)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End (Range)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (rate u)} {M : Sheet u h Q → Motion} {L : ℚ}
    {z : Slot} {i : Fin 8} {t : Build.Test} {k : Lattice.Parts Q}
    {A B : Set V2} {p x y c l r : V2} {b up key : Bool}
    {s d δ : ℝ} {S : LeadsOf u h Q}

open Ten.End (comparisonPlate)
open PhysicalCheck (panel jack height face marks)
open PhysicalHinge (shift_view)
variable {f : z.used (n+3*m)} {e : Build.code Q z i = some (.check t)}
    {large : 10^9 ≤ u} {big : 40000 ≤ L}

def displacement (D : Design Q (rate u)) (z : Slot) (b : Bool) :=
  if b then D.pos z.right else D.pos z.left

theorem along (D : Design Q (rate u)) (z : Slot) (i : Fin 8) (t : Build.Test) (b : Bool) (d : ℝ) :
    face d D z i t 0 b = (· + displacement D z b) '' marks d u z i t b := by
  rw [PhysicalCheck.face]
  apply Set.image_congr
  intro x _
  simp [PhysicalCheck.pose,shift_view,displacement,add_comm]

theorem far_at {v : V2} (axis : sq2 v = 1)
    (k : ∀ x ∈ A, dot2 v x ≤ dot2 v p - 3/2)
    (m : x ∈ convexHull ℝ A) : 1/2 < dist x p := by
  by_contra! e
  have h := abs_le.mp (projection axis (near_iff.mpr e))
  have l := UniversalWrite.hull_bound k m
  simp [dot2] at h l
  linarith only [h,l]

theorem side_interval (a : Range d (rate u^2)) (D : Design Q (rate u)) (z : Slot)
    (i : Fin 8) (t : Build.Test) (b : Bool) (m : x ∈ face d D z i t 0 b) :
    let n := (panel z i b).v
    let y := jack z i b + displacement D z b
    0 ≤ dot2 n x - dot2 n y ∧ dot2 n x - dot2 n y ≤ 4 := by
  rw [along,PhysicalCheck.shape] at m
  obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := m
  obtain ⟨_,l,g⟩ := rectangle a (Lattice.incline_bound _ _) (PhysicalCheck.height_ok _ _ _) hw
  have s := PhysicalCheck.support_height (panel z i b) (jack z i b) 1 w
  simp [dot2] at s ⊢
  constructor <;> linarith only [s,l,g]

theorem pair (a : Range d (rate u^2)) (l : Slide.Near (1/100) (D.pos z.left))
    (r : Slide.Near (1/100) (D.pos z.right)) (i : Fin 8) (t : Build.Test) (b : Bool) :
    Mouth.PairCap (inward z i) (focus z i) (D.pos z.left) (D.pos z.right) (face d D z i t 0 b) ∧
    (∀ x ∈ convexHull ℝ (face d D z i t 0 b), 1/2 < dist x (jack z i (!b))) := by
  have ax := (Ten.Contact.panel_axes z i).second
  have h₁ := abs_le.mp (projection ax l)
  have h₂ := abs_le.mp (projection ax r)
  have p (x) := side_interval (x:=x) a D z i t b
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    have q := p x hx
    cases b <;> simp [panel,jack,displacement,sq2,dot2] at h₁ h₂ ax q ⊢ <;>
      linarith only [h₁,h₂,ax,q]
  · intro x hx
    have q := p x hx
    cases b <;> simp [panel,jack,displacement,sq2,dot2] at h₁ h₂ ax q ⊢ <;>
      linarith only [h₁,h₂,ax,q]
  intro x hx
  apply far_at (panel z i b).axes.second _ hx
  intro y hy
  have q := p y hy
  cases b <;> simp [panel,jack,displacement,sq2,dot2] at h₁ h₂ ax q ⊢ <;>
    linarith only [h₁,h₂,ax,q]

theorem facing_check (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) (b : Bool)
    (q : Mouth.PairCap (inward z i) (focus z i) (D.pos z.left) (D.pos z.right) A) :
    Facing D ⟨Lattice.address f e,b⟩ A := by
  intro a u j
  change a.port.slot = z at u
  change a.port.num = i at j
  have m : a.kind = .compare := by
    have s := a.assigned
    rw [u,j,e] at s
    rw [Tap.kind,← Option.some.inj s]
    rfl
  have x : -(firstPort z i).outward = inward z i := Supply.axial e
  rw [m,Mouth.within,pole_out]
  rcases Port.same (p:=firstPort z i) (q:=a.port) u.symm j.symm with v|v
  · rw [v,show (firstPort z i).outward = -inward z i by rw [← x,neg_neg]]
    exact q.1
  rw [v,Port.peer_outward,x]
  exact q.2

end VertexDecision.Universal.District
