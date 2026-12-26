import VertexDecision.UniversalPhysicalCheckAlign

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

theorem below (h : Connector.Fit L c r) (i : Fin 10) :
    Connector.plate L c r i = 0 ∨ (Connector.plate L c r i).2 < 0 := by
  fin_cases i <;> norm_num [Connector.plate,Prod.ext_iff] <;>
    right <;> linarith only [h.big,h.p,h.p',h.u,h.u',h.lo,h.lo',h.hi,h.hi']

theorem negative (h : Connector.Fit L c r) (T : Pose) (p : V2) :
    peak T.v p (embed T p (Fabric.factor L) '' Set.range (Connector.plate L c r)) := by
  refine ⟨⟨_,Set.mem_range_self 2,?_⟩,?_⟩
  · simp [Connector.plate,embed,Lock.place]
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  rcases below h i with eq|lt
  · left; simp [eq,embed,Lock.place]
  right
  rw [support_height]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (Fabric.factor_pos h.big) lt)

theorem paired {A B : Set V2} (f : peak (-v) p A) (g : peak v p B) :
    convexHull ℝ A ∩ convexHull ℝ B = {p} := by
  apply one_pin f g.1
  intro x hx
  rcases g.2 _ hx with h|h
  · exact le_of_eq (congrArg _ h.symm)
  simp [dot2] at h ⊢
  linarith only [h]

theorem holds {A : Set V2} (f : A.Finite) (h : peak v p A) (s : Stage) :
    ∀ᶠ t : ℝ in 𝓝 0, peak v (s.pose t p) (s.pose t '' A) := by
  have c (x : V2) : ContinuousAt (fun t => dot2 v (s.pose t x)) 0 := by
    exact (show Continuous (dot2 v) by unfold dot2; fun_prop).continuousAt.comp (s.cont x)
  let : Finite A := f
  have a : ∀ᶠ t : ℝ in 𝓝 0, ∀ x : A, x.val = p ∨
      dot2 v (s.pose t x.val) < dot2 v (s.pose t p) := by
    refine eventually_all.mpr fun x => ?_
    rcases h.2 _ x.property with e|e
    · exact Eventually.of_forall fun _ => .inl e
    have lt : dot2 v (s.pose 0 x.val) < dot2 v (s.pose 0 p) := by rwa [s.start,s.start]
    exact ((c _).eventually_lt (c _) lt).mono (fun _ b => .inr b)
  filter_upwards [a] with t g
  refine ⟨Set.mem_image_of_mem _ h.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (g ⟨x,hx⟩).imp (congrArg _) id

def tail (D : Design Q (rate u)) (l : LeadsOf u hu Q) (flip : Bool) (L c r : ℝ) :=
  Set.range (Fabric.marks (Wire.finish l) flip (D.pos (Lattice.owner l)) L c r)

theorem tail_eq (D : Design Q (rate u)) (l : LeadsOf u hu Q) (flip : Bool)
    (big : 40000 ≤ L) (c r : ℝ) :
    tail D l flip L c r =
      embed (Fabric.view (Wire.finish l) flip true) (leadPin D l) (Fabric.factor L) ''
        Set.range (Connector.plate L c r) := by
  rw [tail,← origin_at hu l D,← Set.range_comp]
  apply Set.ext
  intro x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨Fin.rev i,(Fabric.ends big _).trans (by rw [Fin.rev_rev])⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,(Fabric.ends big _).symm⟩

theorem tail_peak (D : Design Q (rate u)) (e : (Wire.onTap l).dev = .check t)
    (flip : Bool) (h : Connector.Fit L c r) :
    peak (leadAxis l).v (leadPin D l) (tail D l flip L c r) := by
  rw [tail_eq _ _ _ h.big]
  have v : (Fabric.view (Wire.finish l) flip true).v = (leadAxis l).v := direction e
  exact v ▸ negative h (Fabric.view (Wire.finish l) flip true) (leadPin D l)

end VertexDecision.Universal.PhysicalCheck
