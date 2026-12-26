import VertexDecision.UniversalPhysicalCheckArm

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

def moving (p : Tap Q) := p.kind = .compare ∧ p.left = false

def motion (hu : 0 < u) (D : Design Q (rate u)) (p : Tap Q) : Arm :=
  arm hu p.port (D.pos p.port.owns) (inward p.port.slot p.port.num)

def stepStage (A : Arm) (k : ℕ) (tile : Bool) : Stage :=
  if k = 47 then if tile then .second A else .first A
  else if k = 46 ∧ tile then .first A else .fixed

def wireStage (hu : 0 < u) (D : Design Q (rate u)) : Wire.Frame u hu Q → Stage
  | .inl _ => .fixed
  | .inr (.inl (a,b)) => if moving a.1 then stepStage (motion hu D a.1) a.2.val b else .fixed
  | .inr (.inr l) => if moving (Wire.onTap l) then .second (motion hu D (Wire.onTap l)) else .fixed

theorem prior_stage (A : Arm) (k : ℕ) (h : k < 48) :
    stepStage A k false = stepStage A (k-1) true := by
  by_cases e : k = 47
  · subst k; rfl
  simp [stepStage,e,show k-1 ≠ 47 by omega,show k-1 ≠ 46 by omega]

theorem support (hu : 0 < u) (D : Design Q (rate u)) (a : Wire.Site Q) :
    wireStage hu D (Wire.link u hu a) = wireStage hu D (Wire.support u hu a) := by
  simp only [Wire.link,Wire.support]
  split
  · rename_i e
    simp [wireStage,e,stepStage]
  simp only [Wire.tile,wireStage,Wire.up]
  split
  · rename_i e
    have k := a.2.isLt
    simp only [e.1,Wire.extent] at k
    simp [Wire.prior,e.1]
    exact prior_stage _ _ k
  rfl

theorem cable (hu : 0 < u) (D : Design Q (rate u)) (l : LeadsOf u hu Q) :
    wireStage hu D (Wire.tail l) = wireStage hu D (Wire.tile u hu (Wire.mouth l)) := by
  simp only [Wire.tile,Wire.tail,Wire.mouth,wireStage]
  split
  · rename_i e
    have f : ∀ c, ∀ a : Bool, c = RodKind.compare → (Wire.last c a).val = 47 := by
      rintro _ _ rfl
      rfl
    rw [f _ _ e.1]
    rfl
  rfl

theorem site_joint (hu : 0 < u) (D : Design Q (rate u)) (a : Wire.Site Q) :
    Stage.Joint (wireStage hu D (Wire.tile u hu a)) (wireStage hu D (Wire.link u hu a))
      (D.pos a.1.port.owns + read u (Trunk.post u (Wire.loc a) (Wire.fromAt a))) := by
  simp only [Wire.tile,Wire.link,wireStage]
  split
  · rename_i e
    simp only [Wire.loc,Wire.fromAt,e.1]
    by_cases f : a.2.val = 46
    · rw [f]
      exact .start (motion hu D a.1)
    by_cases g : a.2.val = 47
    · rw [g]
      change Stage.Joint (.second (motion hu D a.1)) (.first (motion hu D a.1))
        (dock u a.1.port (D.pos a.1.port.owns) 47)
      rw [← middle hu a.1.port (D.pos a.1.port.owns) (inward a.1.port.slot a.1.port.num)]
      exact .elbow _
    simp [stepStage,g,f]
    exact .same _ _
  exact .same _ _

theorem tie_joint (hu : 0 < u) (D : Design Q (rate u)) (a : Wire.Extra u hu Q) :
    let p := Wire.tie u hu a
    Stage.Joint (wireStage hu D p.dst) (wireStage hu D p.src)
      (D.pos (Distance.owner p.dst) + read u p.right) := by
  rcases a with ⟨s,_|_⟩|l
  · simp only [Wire.tie,Wire.contact,support]
    exact .same _ _
  · exact site_joint hu D s
  simp only [Wire.tie,Wire.contact,cable]
  exact .same _ _

theorem wire_joint (hu : 0 < u) (D : Design Q (rate u)) (p : Pin (Wire.Frame u hu Q))
    (e : p ∈ (Wire.frame u hu Q).pins) :
    Stage.Joint (wireStage hu D p.dst) (wireStage hu D p.src)
      (D.pos (Distance.owner p.dst) + read u p.right) := by
  rcases List.mem_append.mp e with a|b
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
    exact .same .fixed _
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp b
  exact tie_joint hu D x

end VertexDecision.Universal.PhysicalCheck
