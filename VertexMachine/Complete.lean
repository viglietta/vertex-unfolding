import VertexMachine.Lower

open Complexity VertexDecision
open VertexDecision.Trace.Build

namespace VertexMachine
noncomputable section
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option Elab.async false

def CompleteOn (domain accepts : Language) : Prop :=
  (∃ g : Word → Word, PolyTime g ∧
    ∀ x, domain x → (accepts x ↔ Binary.sat (g x))) ∧
  (∀ L : Language, PolyRed L Binary.sat →
    ∃ f : Word → Word, PolyTime f ∧ ∀ x, domain (f x) ∧ (L x ↔ accepts (f x)))

theorem simultaneous_hardness (L : Language) (h : PolyRed L Binary.sat) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ x, Binary.restricted (f x) ∧
      (L x ↔ Binary.unfolds (f x)) ∧ (L x ↔ Binary.hasNoncrossing (f x)) := by
  obtain ⟨g,p,t⟩ := h
  obtain ⟨k,q,a⟩ := forward_machine
  exact ⟨_,polyTime_comp q p,fun x =>
    ⟨(a (g x)).1,(t x).trans (a (g x)).2.1,(t x).trans (a (g x)).2.2⟩⟩

theorem complete_between {domain : Language} (small : ∀ x, Binary.restricted x → domain x)
    (large : ∀ x, domain x → Binary.valid x) :
    CompleteOn domain Binary.unfolds ∧ CompleteOn domain Binary.hasNoncrossing := by
  obtain ⟨g,h,p,q,t⟩ := upper_machines
  refine ⟨⟨⟨g,p,fun x b => (t x (large x b)).1⟩,?_⟩,⟨⟨h,q,fun x b => (t x (large x b)).2⟩,?_⟩⟩
  · intro L s
    obtain ⟨f,r,e⟩ := simultaneous_hardness L s
    exact ⟨f,r,fun x => ⟨small _ (e x).1,(e x).2.1⟩⟩
  · intro L s
    obtain ⟨f,r,e⟩ := simultaneous_hardness L s
    exact ⟨f,r,fun x => ⟨small _ (e x).1,(e x).2.2⟩⟩

theorem vertex_unfolding_complete :
    (CompleteOn Binary.valid Binary.unfolds ∧ CompleteOn Binary.valid Binary.hasNoncrossing) ∧
    (CompleteOn Binary.restricted Binary.unfolds ∧
      CompleteOn Binary.restricted Binary.hasNoncrossing) :=
  ⟨complete_between (fun _ => Binary.valid_of_restricted) (fun _ h => h),
    complete_between (fun _ h => h) (fun _ => Binary.valid_of_restricted)⟩

theorem quantitative_reduction :
    ∃ (a : Atlas.Data) (h : a.Agrees) (d : Constants),
      PolyTime (fun x => (Binary.translate h d x).1) ∧
      ∀ x, Binary.Bounds d x (Binary.translate h d x) ∧
        (Binary.sat x ↔ Binary.hasNoncrossing (Binary.translate h d x).1) := by
  obtain ⟨d,r⟩ := Trace.Build.ready
  refine ⟨Atlas.full,Atlas.full_agrees,d,?_,Binary.noncrossing_bounds Atlas.full_agrees r⟩
  exact polyTime_congr (fun x => (Binary.translate_eq Atlas.full_agrees d x).symm) (lower_machine r)

theorem direct_machine_bound :
    ∃ (d : Constants) (M : Machine) (c k : ℕ), ∀ x : Word, ∃ time tape,
      time ≤ powerBound c k x.length ∧
      runInput M time x = some (true,tape) ∧ tape.output = Binary.lower d x ∧
      Binary.restricted tape.output ∧ (Binary.sat x ↔ Binary.unfolds tape.output) ∧
      (Binary.sat x ↔ Binary.hasNoncrossing tape.output) := by
  obtain ⟨d,h⟩ := Trace.Build.ready
  obtain ⟨M,c,k,a⟩ := lower_machine h
  refine ⟨d,M,c,k,fun x => ?_⟩
  obtain ⟨t,y,s,b,e⟩ := a x
  have r := Binary.lower_ok h.correct x
  exact ⟨t,y,s,b,e,by rw [e]; exact ⟨r.1,r.2.1,Binary.lower_opens h x⟩⟩


end
end VertexMachine
