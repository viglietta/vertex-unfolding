import VertexDecision.UniversalPhysicalCheckBound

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
open UniversalWrite (Stage Arm)
open VertexDecision.Universal.Lattice (LeadsOf)
open scoped Classical

variable {L : ℝ} {hu : 0 < u} {a : Tap Q} {l : LeadsOf u hu Q}

open Filter _root_.Topology
variable {c r : ℝ} {b : Bool}
    {used : z.used (n+3*m)} {code : Build.code Q z i = some (.check t)}

def lead (hu : 0 < u) (f : z.used (n+3*m))
    (e : Build.code Q z i = some (.check t)) : Bool → LeadsOf u hu Q
  | false => ⟨Lattice.address f e,.inl ⟨0,by exact Nat.zero_lt_one⟩⟩
  | true => ⟨Lattice.address f e,.inr ⟨0,by exact Nat.zero_lt_one⟩⟩

theorem lead_dev (hu : 0 < u) (f : z.used (n+3*m))
    (e : Build.code Q z i = some (.check t)) (b : Bool) :
    (Wire.onTap (lead hu f e b)).dev = .check t := by cases b <;> rfl

def half (d L c r : ℝ) (hu : 0 < u) (D : Design Q (rate u)) (f : z.used (n+3*m))
    (e : Build.code Q z i = some (.check t)) (ε : ℝ) (b : Bool) :=
  face d D z i t ε b ∪ staged D (lead hu f e b) (sense (lead hu f e b)) L c r ε

theorem lead_bound (a : Range d (rate u^2)) (hu : 0 < u) (D : Design Q (rate u))
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t))
    (h : Connector.Fit L c r) (b : Bool) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ convexHull ℝ (half d L c r hu D f e ε b),
      dot2 (endNormal z i t b) x ≤ limit D z i t ε b := by
  have tail : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ staged D (lead hu f e b) (sense (lead hu f e b)) L c r ε,
      dot2 (endNormal z i t b) x ≤ dot2 (endNormal z i t b) (pin D z i ε b) + 1 := by
    cases b
    · exact tail_bound D (lead_dev hu f e false) h
    exact tail_bound D (lead_dev hu f e true) h
  filter_upwards [tail] with ε g
  refine fun _ hx => UniversalWrite.hull_bound ?_ hx
  rintro x (hx|hx)
  · exact face_bound a D z i t ε b x hx
  exact (g _ hx).trans (add_le_add le_rfl (le_trans (by norm_num) (width a t b).le))

theorem lead_contact (a : Range d (rate u^2)) (hu : 0 < u) (D : Design Q (rate u))
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t))
    (h : Connector.Fit L c r) (b : Bool) :
    ∀ᶠ ε : ℝ in 𝓝 0, convexHull ℝ (face d D z i t ε b) ∩
      convexHull ℝ (staged D (lead hu f e b) (sense (lead hu f e b)) L c r ε) =
        {pin D z i ε b} := by
  cases b
  · exact joined a D (lead_dev hu f e false) (sense (lead hu f e false)) h
  exact joined a D (lead_dev hu f e true) (sense (lead hu f e true)) h

theorem lead_receiver (a : Range (1/L) (rate u^2)) (hu : 0 < u)
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) (b : Bool) :
    let l := lead hu f e b
    Ten.World.Receiver
      ((embed (Fabric.view (Wire.finish l) (sense l) true)
        (read u ((Wire.route u hu Q).site l)) (Fabric.factor L)) ⁻¹'
        convexHull ℝ (marks (1/L) u z i t b)) L := by
  cases b
  · exact accepts a (lead_dev hu f e false)
  exact accepts a (lead_dev hu f e true)

theorem lead_saved (hu : 0 < u) (D : Design Q (rate u)) (f : z.used (n+3*m))
    (e : Build.code Q z i = some (.check t)) (b : Bool) :
    let l := lead hu f e b
    Stage.Joint (stage hu D z i b) (wireStage hu D ((Wire.route u hu Q).base l))
      (leadPin D l) := by
  cases b
  · exact lead_joint D (lead_dev hu f e false)
  exact lead_joint D (lead_dev hu f e true)

theorem whole_gap (a : Range d (rate u^2)) (hu : 0 < u) (D : Design Q (rate u))
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t))
    (h : Connector.Fit L c r) :
    ∀ᶠ ε : ℝ in 𝓝 0, Separation (half d L c r hu D f e ε false)
      (half d L c r hu D f e ε true) (normal z i t) (slack D z i t + ε) := by
  filter_upwards [lead_bound a hu D f e h false,lead_bound a hu D f e h true] with ε left right
  constructor
  · intro x hx y hy
    have l := left x hx
    have r := right y hy
    rw [← pair_gap D e]
    rw [signs] at l r
    simp only [Bool.false_eq_true,ite_false,ite_true,dot2,Prod.fst_neg,Prod.snd_neg,
      Prod.fst_sub,Prod.snd_sub] at l r ⊢
    linarith only [l,r]
  obtain ⟨x,hx,y,hy,g⟩ := (projection a D e ε).attained
  exact ⟨x,convexHull_mono Set.subset_union_left hx,y,convexHull_mono Set.subset_union_left hy,g⟩

end VertexDecision.Universal.PhysicalCheck
