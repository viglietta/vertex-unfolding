import VertexDecision.UniversalPhysicalCheckPair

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

def limit (D : Design Q (rate u)) (z : Slot) (i : Fin 8) (t : Build.Test) (ε : ℝ)
    (b : Bool) :=
  dot2 (endNormal z i t b) (pin D z i ε b) + (23/8 + height u t b)

theorem width (a : Range d (rate u^2)) (t : Build.Test) (b : Bool) :
    2 < 23/8 + height u t b := by
  have e := (abs_le.mp (height_ok u t b)).1
  nlinarith only [a.low,a.top,e]

theorem tail_bound (D : Design Q (rate u)) (e : (Wire.onTap l).dev = .check t)
    (h : Connector.Fit L c r) :
    let a := Wire.onTap l
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ staged D l (sense l) L c r ε,
      dot2 (endNormal a.port.slot a.port.num t (!a.left)) x ≤
        dot2 (endNormal a.port.slot a.port.num t (!a.left)) (pin D a.port.slot a.port.num ε (!a.left)) + 1 := by
  let a := Wire.onTap l
  let v := endNormal a.port.slot a.port.num t (!a.left)
  let w := wireStage hu D ((Wire.route u hu Q).base l)
  let S := tail D l (sense l) L c r
  let : Finite S := Set.finite_range _
  have c' (x : V2) : ContinuousAt (fun t => dot2 v (w.pose t x)) 0 := by
    exact (show Continuous (dot2 v) by unfold dot2; fun_prop).continuousAt.comp (w.cont x)
  have b' : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x : S,
      dot2 v (w.pose ε x.val) < dot2 v (w.pose ε (leadPin D l)) + 1 := by
    refine eventually_all.mpr fun x => ?_
    apply (c' x.val).eventually_lt ((c' (leadPin D l)).add continuousAt_const)
    simp only [Pi.add_apply,w.start]
    have m : x.val ∈ tail D l (sense l) L c r := x.property
    rw [tail_eq _ _ _ h.big,aligned e] at m
    exact setback h (leadAxis l) (leadPin D l) (Lattice.incline_bound a.port.num t) _ m
  filter_upwards [b',saved D e] with ε k g
  rw [← g]
  rintro _ ⟨x,hx,rfl⟩
  exact (k ⟨x,hx⟩).le

theorem face_bound (a : Range d (rate u^2)) (D : Design Q (rate u))
    (z : Slot) (i : Fin 8) (t : Build.Test) (ε : ℝ) (b : Bool) :
    ∀ x ∈ face d D z i t ε b, dot2 (endNormal z i t b) x ≤ limit D z i t ε b := by
  rw [face,shape]
  rintro _ ⟨_,⟨_,hx,rfl⟩,rfl⟩
  have v := comparison_support a (Lattice.incline_bound i t) (height_ok u t b) _ hx
  have e (x : V2) : dot2 (endNormal z i t b)
      ((pose D z i ε b).view (embed (panel z i b) (jack z i b) 1 x)) =
      dot2 (endNormal z i t b) (pin D z i ε b) + (x.2-incline i t*x.1) := by
    obtain ⟨left,right⟩ := normals (panel z i b).axes (incline i t)
    simp only [endNormal,pin,pose,shift_view,embed,one_smul,Lock.place,dot2,
      Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at left right ⊢
    linear_combination x.1*left + x.2*right
  rw [e,limit]
  exact add_le_add le_rfl v

theorem pair_gap (D : Design Q (rate u)) (e : Build.code Q z i = some (.check t)) (ε : ℝ) :
    -(limit D z i t ε true) - limit D z i t ε false = slack D z i t + ε := by
  have g : dot2 (normal z i t) (inward z i) = 1 := (normals (panel_axes z i) _).2
  rw [← gap D e,limit,limit,signs,signs]
  simp only [ite_true,Bool.false_eq_true,ite_false,start,stop,pin,pose,shift_view,jack,
    height,dot2,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,
    Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at g ⊢
  linear_combination (23/4+ε+t.rise (rate u^4))*g

end VertexDecision.Universal.PhysicalCheck
