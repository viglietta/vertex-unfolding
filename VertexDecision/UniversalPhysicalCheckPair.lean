import VertexDecision.UniversalPhysicalCheckTail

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

variable {c r : ℝ}

def staged (D : Design Q (rate u)) (l : LeadsOf u hu Q) (flip : Bool) (L c r ε : ℝ) :=
  (wireStage hu D ((Wire.route u hu Q).base l)).pose ε '' tail D l flip L c r

theorem saved (D : Design Q (rate u)) (e : (Wire.onTap l).dev = .check t) :
    let a := Wire.onTap l
    let wire := wireStage hu D ((Wire.route u hu Q).base l)
    ∀ᶠ ε : ℝ in 𝓝 0,
      wire.pose ε (leadPin D l) = pin D a.port.slot a.port.num ε (!a.left) := by
  let a := Wire.onTap l
  let wire := wireStage hu D ((Wire.route u hu Q).base l)
  let main := stage hu D a.port.slot a.port.num (!a.left)
  filter_upwards [wire.works_near (show (0:ℝ) < 1 by norm_num),
    main.works_near (show (0:ℝ) < 1 by norm_num)] with ε h w
  have k := (lead_pinned (d:=1) D e h w).1
  rw [Wire.site_eq,socket_pos hu _ e] at k
  rw [leadPin,Wire.site_eq,socket_pos hu _ e]
  exact k

theorem joined (a : Range d (rate u^2)) (D : Design Q (rate u)) (e : (Wire.onTap l).dev = .check t)
    (flip : Bool) (h : Connector.Fit L c r) :
    let b := Wire.onTap l
    ∀ᶠ ε : ℝ in 𝓝 0,
      convexHull ℝ (face d D b.port.slot b.port.num t ε (!b.left)) ∩
        convexHull ℝ (staged D l flip L c r ε) = {pin D b.port.slot b.port.num ε (!b.left)} := by
  let wire := wireStage hu D ((Wire.route u hu Q).base l)
  filter_upwards [saved D e,holds (Set.finite_range _) (tail_peak D e flip h) wire] with ε eq v
  rw [eq] at v
  exact paired (panel_peak a D _ _ _ _ _) v

theorem attached (a : Range d (rate u^2)) (D : Design Q (rate u))
    (e : (Wire.onTap l).dev = .check t) (flip : Bool) (h : Connector.Fit L c r) :
    let b := Wire.onTap l
    convexHull ℝ (face d D b.port.slot b.port.num t 0 (!b.left)) ∩
      convexHull ℝ (tail D l flip L c r) = {leadPin D l} := by
  have g := tail_peak D e flip h
  rw [pin_at D e] at g ⊢
  exact paired (panel_peak a D _ _ _ _ _) g

def endNormal (z : Slot) (i : Fin 8) (t : Build.Test) (b : Bool) :=
  (panel z i b).v - incline i t • (panel z i b).u

theorem signs (z : Slot) (i : Fin 8) (t : Build.Test) (b : Bool) :
    endNormal z i t b = if b then -(normal z i t) else normal z i t := by
  cases b <;> simp [endNormal,panel,normal]
  abel

theorem overhang (h : Connector.Fit L c r) (i : Fin 10) :
    |(Connector.plate L c r i).1| ≤ 2*L+1 := by
  rw [abs_le]
  fin_cases i <;> constructor <;> norm_num [Connector.plate] <;> linarith only [h.big]

theorem setback (h : Connector.Fit L c r) (T : Pose) (p : V2) (slope : |j| ≤ 1)
    (x : V2) (hx : x ∈ embed T p (Fabric.factor L) '' Set.range (Connector.plate L c r)) :
    dot2 (T.v-j • T.u) x < dot2 (T.v-j • T.u) p + 1 := by
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hx
  have w : ∀ x : V2, dot2 (T.v-j • T.u) (embed T p (Fabric.factor L) x) =
      dot2 (T.v-j • T.u) p + Fabric.factor L * (x.2 - j*x.1) := by
    intro x
    obtain ⟨k,v⟩ := normals T.axes j
    simp [embed,dot2,Lock.place] at k v ⊢
    linear_combination Fabric.factor L * x.1 * k + Fabric.factor L * x.2 * v
  rw [w,add_lt_add_iff_left,Fabric.factor,one_div,inv_mul_lt_iff₀ (by linarith only [h.big])]
  have y : (Connector.plate L c r i).2 ≤ 0 :=
    (below h i).elim (fun q => by rw [q]; exact le_rfl) le_of_lt
  have b := (abs_le.mp (show |j*(Connector.plate L c r i).1| ≤ 2*L+1 by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) slope).trans (overhang h i))).1
  linarith only [h.big,y,b]

end VertexDecision.Universal.PhysicalCheck
