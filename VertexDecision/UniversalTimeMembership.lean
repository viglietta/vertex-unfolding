import VertexDecision.UniversalTimeRank

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR FrameRecover Scan

namespace VertexMachine.Universal
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false


set_option synthInstance.maxSize 16384
attribute [local instance] included side


open Variants FrameInvariant

def language (p : Policy) (x : Word) := Geometric (Binary.surface x) p

def output (p : Policy) (x : VertexMachine.Good) :=
  PolicyPrint.print (view x) (nextFrame x) p

theorem outputT (p : Policy) : Fast original (output p) :=
  printT access frameT p

theorem output_spec (p : Policy) (x : VertexMachine.Good) :
    (output p x).length ≤ PolicyPrint.outputBound (original x).length ∧
    (language p (original x) ↔ Binary.sat (output p x)) := by
  have s := table_sphere x.val x.property
  obtain ⟨D,k⟩ := make_correct (FIdx x) (VIdx x) x.val.includes (Rim.byRows x.val.includes) s
  have c : Faithful D (nextFrame x) := k
  have h := PolicyPrint.valid_table x.val x.property (nextFrame x) p
  rw [PolicyPrint.emit,dite_eq_left (positive x)] at h
  refine ⟨h.1,?_⟩
  rw [language,original,Binary.surface_ok]
  refine Iff.trans ?_ h.2.symm
  exact ⟨fun ⟨_,_,q,w⟩ => (invariant s q c p).mp w,fun w => ⟨D,nextFrame x,c,w⟩⟩

theorem bounded (p : Policy) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ x, Binary.valid x →
      (f x).length ≤ PolicyPrint.outputBound x.length ∧
      (language p x ↔ Binary.sat (f x)) := by
  obtain ⟨f,h,e⟩ := outputT p
  refine ⟨f,h,?_⟩
  rintro _ ⟨t,rfl,ok⟩
  have eq : f (Binary.table t) = output p ⟨t,ok⟩ := e ⟨t,ok⟩
  rw [eq]
  exact output_spec p ⟨t,ok⟩

theorem membership (p : Policy) : Reduces (language p) := by
  obtain ⟨f,h,e⟩ := bounded p
  exact ⟨f,h,fun x v => (e x v).2⟩

theorem machine_bound (p : Policy) :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      (Binary.valid x → tape.output.length ≤ PolicyPrint.outputBound x.length ∧
        (Geometric (Binary.surface x) p ↔ Binary.sat tape.output)) := by
  obtain ⟨f,⟨M,c,k,r⟩,ok⟩ := bounded p
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,o,h,e⟩ := r x
  exact ⟨t,y,o,h,by rw [e]; exact ok x⟩

end
end VertexMachine.Universal

