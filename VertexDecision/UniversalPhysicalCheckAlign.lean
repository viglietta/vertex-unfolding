import VertexDecision.UniversalPhysicalCheckSocket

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

def leadAxis (l : LeadsOf u hu Q) :=
  panel (Wire.onTap l).port.slot (Wire.onTap l).port.num (!(Wire.onTap l).left)

def leadPin (D : Design Q (rate u)) (l : LeadsOf u hu Q) :=
  D.pos (Lattice.owner l) + read u ((Wire.route u hu Q).site l)

def sense (l : LeadsOf u hu Q) :=
  decide (Fabric.across (Wire.loc (Wire.mouth l)) (Wire.endAt l) ≠ (leadAxis l).u)

theorem direction (e : (Wire.onTap l).dev = .check t) :
    Fabric.shaft (Wire.loc (Wire.mouth l)) (Wire.endAt l) = (leadAxis l).v := by
  let a := Wire.onTap l
  have r : (poleAt a.port).ray 1 =
      if a.left then -Lattice.side a.port.slot a.port.num else Lattice.side a.port.slot a.port.num :=
    Wire.normal (a.assigned.trans (congrArg some e)) a.left
  rw [Fabric.shaft,Wire.endAt,Wire.loc,Wire.mouth]
  simp only [Wire.outer,← neg_sub (Wire.atPort _ (_ + (0,1))) (Wire.atPort _ _),Wire.delta]
  rw [r]
  change realPt _ = (panel a.port.slot a.port.num (!a.left)).v
  cases eq : a.left <;> simp [panel,Lattice.neg_real,Lattice.side_ok]

theorem axial {x y : Pt} {T : Pose} (e : step x y) (h : T.org = 0)
    (f : Fabric.shaft x y = T.v) :
    Fabric.view e (decide (Fabric.across x y ≠ T.u)) true = T := by
  have eq : Fabric.across x y = Lock.perp T.v := by
    rw [← f]
    ext <;> simp [Fabric.across,Fabric.shaft,Lock.perp,realPt,Trunk.transverse]
  have a : Slide.Axes T.v T.u := ⟨T.axes.second,T.axes.first,by
    have g := T.axes.perp
    simp only [dot2] at g ⊢
    linarith only [g]⟩
  have g : Fabric.hand (decide (Fabric.across x y ≠ T.u)) (Fabric.across x y) = T.u := by
    by_cases m : Fabric.across x y = T.u
    · simp [m,Fabric.hand]
    have w := (Lock.signs a).resolve_left (fun k => m (eq.trans k.symm))
    rw [show decide (Fabric.across x y ≠ T.u) = true by exact decide_eq_true m]
    exact (congrArg Neg.neg eq).trans w.symm
  cases T
  simp only [Fabric.view,Fabric.hand,Bool.not_true,Bool.false_eq_true,ite_false,
    decide_eq_true_eq] at g h f ⊢
  subst_vars
  congr

theorem aligned (e : (Wire.onTap l).dev = .check t) :
    Fabric.view (Wire.finish l) (sense l) true = leadAxis l := by
  apply axial _ _ (direction e)
  unfold leadAxis panel
  split <;> rfl

theorem origin_at (hu : 0 < u) (l : LeadsOf u hu Q) (D : Design Q (rate u)) :
    Fabric.center (Wire.loc (Wire.mouth l)) (Wire.endAt l) (D.pos (Lattice.owner l)) true =
      leadPin D l := by
  change _ = _ + read u (Trunk.post u (Wire.endAt l) (Wire.loc (Wire.mouth l)))
  rw [(Trunk.ends _ _ _).2.read_eq hu]
  simp [Fabric.center,Fabric.tip,Fabric.hand,Fabric.shaft]

theorem pin_at (D : Design Q (rate u)) (e : (Wire.onTap l).dev = .check t) :
    leadPin D l =
      pin D (Wire.onTap l).port.slot (Wire.onTap l).port.num 0 (!(Wire.onTap l).left) := by
  rw [leadPin,pin,side,Wire.owns,Wire.site_eq,socket_pos hu _ e]

theorem accepts (a : Range (1/L) (rate u^2)) (e : (Wire.onTap l).dev = .check t) :
    Ten.World.Receiver
      ((embed (Fabric.view (Wire.finish l) (sense l) true)
        (read u ((Wire.route u hu Q).site l)) (Fabric.factor L)) ⁻¹'
        convexHull ℝ (marks (1/L) u (Wire.onTap l).port.slot (Wire.onTap l).port.num t
          (!(Wire.onTap l).left))) L := by
  rw [aligned e,Wire.site_eq,socket_pos hu _ e]
  exact socket_receives a _ _ _ _

end VertexDecision.Universal.PhysicalCheck
