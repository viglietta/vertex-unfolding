import VertexDecision.UniversalComplete
import ValidMachine

namespace VertexMachine
open Complexity VertexDecision VertexDecision.Variants FrameInvariant
open Bloom.Search.Binary.Gen
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def CompleteLanguage (L : Language) :=
  PolyRed L Binary.sat ∧ ∀ A : Language, PolyRed A Binary.sat → PolyRed A L

theorem total_on {D L : Language} (b : Bit id (fun w => decide (D w))) (a : CompleteOn D L) :
    CompleteLanguage (fun w => D w ∧ L w) := by
  obtain ⟨⟨g,t,r⟩,h⟩ := a
  let no := Binary.sentence (.const false : ETR.Formula (Fin 0))
  have bad : ¬Binary.sat no := by
    unfold no
    rw [Binary.sentence_sat]
    simp [ETR.Formula.eval]
  refine ⟨⟨_, Fast.done (b.branch ((Fast.self id).call t) (Fast.const no)), ?_⟩,?_⟩
  · intro w
    by_cases q : D w
    · simpa [q] using r w q
    simp [q,bad]
  intro A a
  obtain ⟨f,z,k⟩ := h A a
  exact ⟨f,z,fun w => ⟨fun e => ⟨(k w).1,(k w).2.mp e⟩,fun e => (k w).2.mpr e.2⟩⟩

namespace Universal

def tight (t : Table) := ∃ v, Flags.mass (fun i => t.includes i v) = 25

def exactBounds (w : Word) := boundedIncidence w ∧ tight (Binary.surface w)

theorem exact_bit : Check.Test id exactBounds := by
  have h : Check.Test id (fun w => ∃ t : Table, Binary.table t = w ∧ tight t) :=
    check_table (p := tight) Check.tightT.bit
  refine (Check.restrictedT.and h).iff fun w => ?_
  constructor
  · rintro ⟨k,t,rfl,r⟩
    exact ⟨k,by rwa [Binary.surface_ok]⟩
  rintro ⟨k,r⟩
  refine ⟨k,?_⟩
  obtain ⟨t,rfl,_⟩ := k.1
  rw [Binary.surface_ok] at r
  exact ⟨t,rfl,r⟩

theorem strongest_implies {w : Word} (h : language strongest w) (p : Policy) :
    language p w := by
  obtain ⟨D,d,c,F,connected,⟨j,g,a,b,_⟩,rule⟩ := h
  obtain ⟨T,k⟩ := ContactOptions.strict_iff.mp rule
  exact ⟨D,d,c,F,connected,strongest_all k g (a rfl) (b rfl) p⟩

theorem simultaneous (p : Policy) (w : Word) :
    agreement w ∧ language p w ↔ exactBounds w ∧ language strongest w := by
  constructor
  · rintro ⟨h,l⟩
    exact ⟨exact_incidence h,(h.2.2 p strongest).mp l⟩
  rintro ⟨⟨h,v,e⟩,l⟩
  have all := strongest_implies l
  exact ⟨⟨(incidence_iff w).mp h,⟨v,(incident_faces h.1 v).symm.trans e⟩,
    fun a b => iff_of_true (all a) (all b)⟩,all p⟩

theorem agreement_total (p : Policy) :
    CompleteLanguage (fun w => agreement w ∧ language p w) := by
  rw [show (fun w => agreement w ∧ language p w) =
      (fun w => exactBounds w ∧ language strongest w) from
        funext fun w => propext (simultaneous p w)]
  exact total_on exact_bit.bit
    (complete_domain (fun _ h => exact_incidence h) (fun _ h => h.1.1) strongest)

end Universal
end
end VertexMachine
