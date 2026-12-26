import VertexDecision.UniversalDistrictDoor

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

open PhysicalHinge (Installed socket shift_view)
open Ten.Contact (tipPlate)
variable {mbr : Member} {Z : Member → Pose} {f : z.used (n+3*m)} {e : Build.code Q z 3 = some .hinge}
    {large : 10^9 ≤ u} {big : 40000 ≤ L}

theorem facing_hinge (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge) (j : Member)
    (q : Mouth.both (focus z 3 + D.pos z.left) (focus z 3 + D.pos z.right) A) :
    Facing D ⟨Lattice.address f e,j⟩ A := by
  intro a u i
  change a.port.slot = z at u
  change a.port.num = 3 at i
  have m : a.kind = .hinge := by
    have s := a.assigned
    rw [u,i,e] at s
    rw [Tap.kind,← Option.some.inj s]
    rfl
  have v := a.oriented
  rw [m] at v
  change poleAt a.port = if a.left then Pole.top else Pole.bottom at v
  rw [m,v,Port.owns,u,i,Tap.left]
  cases a.port.left
  · exact q.2
  exact q.1

theorem hinge_window (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (small : Bounded D (1/100)) (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge)
    (v : Installed (1/L) u z (D.pos z.left) (D.pos z.right) Z) (mbr : Member) :
    Window D h large big ⟨Lattice.address f e,mbr⟩ (live (1/L) u z Z mbr) := by
  obtain ⟨xl,xr⟩ := endpoints (s:=z) (L:=n+3*m) f
  have w := strip_hinge large (Device.range large big) (small _ xl) (small _ xr) v mbr
  have bound (x : V2) (p : x ∈ live (1/L) u z Z mbr) :=
    limits (small _ xl) (small _ xr) (w x p)
  refine ⟨fun x p => (bound x p).2,facing_hinge f e mbr
    (Mouth.window_clear _ (fun x p => (bound x p).1)),?_⟩
  intro S same
  obtain ⟨up,key,rfl⟩ := entrances f e same
  rw [latch]
  by_cases m : mbr = socket up key
  · subst mbr
    exact .inl ⟨rfl,(at_door h large big f e v up key).symm⟩
  rw [door_pin]
  right
  exact ⟨fun q => m (eq_of_heq (Sigma.mk.inj q.symm).2),fun _ p => remote (convex_strip w _ p) m⟩

theorem placed_hinge (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge) (Z : Member → Pose) (j : Member) :
    nominal h large big ⟨Lattice.address f e,j⟩ (.inl rfl) (Z j) = live (1/L) u z Z j := by
  exact congrArg (Set.image (Z j).view) (hinge_shape h large big f e j rfl)

theorem placed_check (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) (b : Bool) :
    nominal h large big ⟨Lattice.address f e,b⟩ (.inr ⟨t,rfl⟩) (PhysicalCheck.pose D z i 0 b) =
      PhysicalCheck.face (1/L) D z i t 0 b := by
  exact congrArg (Set.image (PhysicalCheck.pose D z i 0 b).view) (panel_shape h large big f e b rfl)

end VertexDecision.Universal.District
