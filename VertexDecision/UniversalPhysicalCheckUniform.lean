import VertexDecision.UniversalPhysicalCheckStation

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

open Branches
open Connector (long short)
open VertexDecision.Universal.Lattice (Address)

structure Trial (hu : 0 < u) (L : ℝ) (D : Design Q (rate u)) (f : z.used (n+3*m))
    (e : Build.code Q z i = some (.check t)) (ε : ℝ) : Prop where
  contacts : ∀ b, convexHull ℝ (face (1/L) D z i t ε b) ∩
    convexHull ℝ (staged D (lead hu f e b) (sense (lead hu f e b)) L (long L) (short L) ε) =
      {pin D z i ε b}
  clearance : Separation (half (1/L) L (long L) (short L) hu D f e ε false)
    (half (1/L) L (long L) (short L) hu D f e ε true) (normal z i t) (slack D z i t + ε)
  apart : Disjoint (convexHull ℝ (half (1/L) L (long L) (short L) hu D f e ε false))
    (convexHull ℝ (half (1/L) L (long L) (short L) hu D f e ε true))

theorem trial (large : 10^9 ≤ u) (big : 40000 ≤ L) (D : Design Q (rate u))
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Trial (Lattice.positive large) L D f e ε := by
  have hu := Lattice.positive large
  have sm := Lattice.tiny large
  have a := params (show 10000 ≤ L by linarith) sm.1 (sm.2.trans (by norm_num))
  have h := (Connector.design big).1
  have joints := eventually_all.mpr (lead_contact a hu D f e h)
  filter_upwards [self_mem_nhdsWithin,
    (whole_gap a hu D f e h).filter_mono nhdsWithin_le_nhds,
    joints.filter_mono nhdsWithin_le_nhds] with ε pos g w
  exact ⟨w,g,g.clear (add_pos_of_nonneg_of_pos (D.pass f e) pos)⟩

def Checked (hu : 0 < u) (L : ℝ) (D : Design Q (rate u)) (p : Address Q) (ε : ℝ) :=
  ∀ t, ∀ e : p.val.dev = .check t, Trial hu L D p.val.use (p.val.assigned.trans (congrArg some e)) ε

theorem trials (large : 10^9 ≤ u) (big : 40000 ≤ L) (D : Design Q (rate u)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : Address Q, Checked (Lattice.positive large) L D p ε := by
  refine eventually_all.mpr fun p => ?_
  by_cases k : ∃ t, p.val.dev = .check t
  · obtain ⟨t,e⟩ := k
    filter_upwards [trial large big D p.val.use
      (p.val.assigned.trans (congrArg some e))] with ε s
    intro t' e'
    obtain rfl := Device.check.inj (e'.symm.trans e)
    exact s
  exact Eventually.of_forall fun _ t e => (k ⟨t,e⟩).elim

theorem equal_pin (hu : 0 < u) (p : Pin (Wire.Frame u hu Q))
    (e : p ∈ (Wire.frame u hu Q).pins) : p.left = p.right := by
  rcases List.mem_append.mp e with h|h
  · obtain ⟨x,g,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨x,_|_⟩,_,rfl⟩ := List.mem_map.mp g <;> rfl
  obtain ⟨⟨a,_|_⟩|l,_,rfl⟩ := List.mem_map.mp h <;> rfl

def wireView (hu : 0 < u) (D : Design Q (rate u)) (ε : ℝ) (i : Wire.Frame u hu Q) (x : XY) :=
  (wireStage hu D i).pose ε (D.pos (Distance.owner i) + read u x)

theorem wire_saved (hu : 0 < u) (D : Design Q (rate u)) {P : Turn → Prop}
    (all : ∀ i, Stage.Works ε P (wireStage hu D i)) (p : Pin (Wire.Frame u hu Q))
    (e : p ∈ (Wire.frame u hu Q).pins) :
    wireView hu D ε p.src p.left = wireView hu D ε p.dst p.right := by
  rw [wireView,wireView,equal_pin hu p e,Distance.pin_owners p e]
  exact ((wire_joint hu D p e).saved (all _) (all _)).symm

def drives (hu : 0 < u) (D : Design Q (rate u)) :
    Wire.Frame u hu Q ⊕ (Address Q × Bool) → Stage
  | .inl i => wireStage hu D i
  | .inr (p,b) => stage hu D p.val.port.slot p.val.port.num b

def Legal (L δ : ℝ) (k : ℕ) (a : ℕ → Turn) (q : Turn) :=
  Retreat.near δ q ∧ Ten.acceptsTurn L (a (k+2)) q

structure Together (hu : 0 < u) (L : ℝ) (D : Design Q (rate u)) (ε : ℝ) (P : Turn → Prop) : Prop where
  works : ∀ i, Stage.Works ε P (drives hu D i)
  shared : ∀ p ∈ (Wire.frame u hu Q).pins,
    wireView hu D ε p.src p.left = wireView hu D ε p.dst p.right
  tests : ∀ p, Checked hu L D p ε

theorem simultaneous (large : 10^9 ≤ u) (big : 40000 ≤ L) (D : Design Q (rate u))
    (k : ℕ) (pos : 0 < δ) :
    ∃ a : ℕ → Turn, (∀ i, Narrow.Small (a i) ∧ 0 < (a i).s ∧ (a i).s < δ) ∧
      Ten.StrictSeries a k (long L) ∧ Ten.StrictSeries a k (short L) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, Together (Lattice.positive large) L D ε (Legal L δ k a) := by
  have hu := Lattice.positive large
  obtain ⟨a,g,l,s,w⟩ := UniversalWrite.all_work (drives hu D) k big pos
  refine ⟨a,g,l,s,?_⟩
  filter_upwards [w.filter_mono nhdsWithin_le_nhds,trials large big D] with ε all each
  exact ⟨all,wire_saved hu D (P:=Legal L δ k a) (fun i => all (.inl i)),each⟩

end VertexDecision.Universal.PhysicalCheck
