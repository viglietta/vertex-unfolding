import VertexDecision.UniversalDistrictCheck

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

def nominal (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (k : Lattice.Parts Q) (g : Device.supported k.1) (Z : Pose) :=
  let P := Beam.panel h Q large big
  Z.view '' Awning.corners (P.rest (.inr k) (Device.passive g h k.2))

theorem selected (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (k : Lattice.Parts Q) (g : Device.supported k.1)
    (q : Decor.active (u:=u) (h:=h) (.inr k) = false) :
    (Beam.panel h Q large big).rest (.inr k) q = Device.install h large big k g := by
  change (Beam.partAt (h:=h) large big k q).val = _
  unfold Beam.partAt
  split
  · rfl
  contradiction

theorem panel_shape (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) (b : Bool)
    (q : Decor.active (u:=u) (h:=h) (.inr ⟨Lattice.address f e,b⟩) = false) :
    Awning.corners ((Beam.panel h Q large big).rest (.inr ⟨Lattice.address f e,b⟩) q) =
      marks (1/L) u z i t b := by
  rw [selected h large big _ (.inr ⟨t,rfl⟩)]
  exact Device.check_marks h large big f e b

theorem check_pin (h : 0 < u) (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t))
    (b : Bool) : cable (PhysicalCheck.lead h f e b) = jack z i b := by
  rw [cable,Wire.site_eq,PhysicalCheck.socket_pos h _ (PhysicalCheck.lead_dev h f e b)]
  cases b <;> rfl

theorem at_panel (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) (b : Bool) :
    Awning.placed D large big (PhysicalCheck.lead h f e b) = face (1/L) D z i t 0 b := by
  rw [along]
  cases b
  · exact congrArg (fun s : Set V2 => (· + D.pos z.left) '' s) (panel_shape h large big f e false rfl)
  exact congrArg (fun s : Set V2 => (· + D.pos z.right) '' s) (panel_shape h large big f e true rfl)

theorem panel_window (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (small : Bounded D (1/100)) (f : z.used (n+3*m))
    (e : Build.code Q z i = some (.check t)) (b : Bool) :
    Window D h large big ⟨Lattice.address f e,b⟩ (face (1/L) D z i t 0 b) := by
  obtain ⟨xl,xr⟩ := endpoints (s:=z) (L:=n+3*m) f
  have a := Device.range large big
  obtain ⟨p,v⟩ := pair a (small _ xl) (small _ xr) i t b
  refine ⟨?_,facing_check f e b p,?_⟩
  · rw [along]
    have s : Slide.Near (1/100) (displacement D z b) := by
      cases b
      · exact small _ xl
      exact small _ xr
    rintro _ ⟨x,hx,rfl⟩
    exact (dist_triangle _ x _).trans
      ((add_le_add (Distance.drift s) (check_box a z i t b _ hx)).trans (by norm_num))
  intro S same
  have v₁ : ∃ c, PhysicalCheck.lead h f e c = S := by
    rcases S with ⟨a,r⟩
    change a = Lattice.address f e at same
    subst a
    rcases r with r|r <;> change Fin 1 at r <;> fin_cases r
    · exact ⟨false,rfl⟩
    exact ⟨true,rfl⟩
  obtain ⟨c,rfl⟩ := v₁
  have j : endpiece (PhysicalCheck.lead h f e c) =
      (⟨Lattice.address f e,c⟩ : Lattice.Parts Q) := by cases c <;> rfl
  by_cases s : c=b
  · subst c
    exact .inl ⟨j,(at_panel h large big D f e b).symm⟩
  right
  refine ⟨?_,?_⟩
  · rw [j]
    exact fun a => s (eq_of_heq (Sigma.mk.inj a).2)
  rw [check_pin,show c = !b from by cases c <;> cases b <;> first | rfl | contradiction]
  exact v

end VertexDecision.Universal.District
