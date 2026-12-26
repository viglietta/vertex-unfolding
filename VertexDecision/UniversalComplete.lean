import VertexDecision.UniversalCompassReduction
import VertexDecision.UniversalTimeCatalogue
import VertexMachine.Complete

open Complexity VertexDecision VertexDecision.Variants VertexDecision.FrameInvariant
namespace VertexMachine.Universal
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option Elab.async false

def boundedFaces (x : Word) :=
  Binary.valid x ∧ (∀ i, Flags.mass ((Binary.surface x).includes i) ≤ 12) ∧
    ∀ v, Flags.mass (Rim.byRows (Binary.surface x).includes v) ≤ 25

def agreement (x : Word) :=
  boundedFaces x ∧ (∃ v, Flags.mass (Rim.byRows (Binary.surface x).includes v) = 25) ∧
    ∀ p q : Policy, language p x ↔ language q x

theorem shared_reduction :
    ∃ f : Word → Word, PolyTime f ∧ ∀ x, agreement (f x) ∧
      ∀ p : Policy, Binary.sat x ↔ language p (f x) := by
  obtain ⟨f,t,h⟩ := VertexDecision.Universal.Compass.reduction
  refine ⟨f,t,fun x => ?_⟩
  have b := h x
  exact ⟨⟨⟨b.valid,b.sides,b.degree⟩,b.tight,
    fun p q => (b.answer p).trans (b.answer q).symm⟩,fun p => (b.answer p).symm⟩

theorem same_machine :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      Binary.valid tape.output ∧
      (∀ i, Flags.mass ((Binary.surface tape.output).includes i) ≤ 12) ∧
      (∀ v, Flags.mass (Rim.byRows (Binary.surface tape.output).includes v) ≤ 25) ∧
      (∃ v, Flags.mass (Rim.byRows (Binary.surface tape.output).includes v) = 25) ∧
      ∀ p : Policy, Binary.sat x ↔ Geometric (Binary.surface tape.output) p := by
  obtain ⟨f,⟨M,c,k,r⟩,h⟩ := shared_reduction
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,b,q,e⟩ := r x
  obtain ⟨⟨⟨a,u,d⟩,v,_⟩,g⟩ := h x
  refine ⟨t,y,b,q,?_⟩
  rw [e]
  exact ⟨a,u,d,v,g⟩

theorem normalize (p : Policy) :
    ∃ f : Word → Word, PolyTime f ∧ (∀ x, agreement (f x)) ∧
      ∀ x, Binary.valid x → ∀ q : Policy, language p x ↔ language q (f x) := by
  obtain ⟨g,t,u⟩ := bounded p
  obtain ⟨f,s,b⟩ := shared_reduction
  exact ⟨_,polyTime_comp s t,fun x => (b (g x)).1,
    fun x h q => (u x h).2.trans ((b (g x)).2 q)⟩

theorem complete_domain {domain : Language} (small : ∀ x, agreement x → domain x)
    (large : ∀ x, domain x → Binary.valid x) (p : Policy) :
    CompleteOn domain (language p) := by
  obtain ⟨g,h,t⟩ := bounded p
  refine ⟨⟨g,h,fun x b => (t x (large x b)).2⟩,?_⟩
  rintro L ⟨j,q,r⟩
  obtain ⟨f,s,b⟩ := shared_reduction
  exact ⟨_,polyTime_comp s q,fun x => ⟨small _ (b (j x)).1,(r x).trans ((b (j x)).2 p)⟩⟩

theorem all_64_complete :
    Fintype.card Policy = 64 ∧
    ∀ p : Policy,
      CompleteOn Binary.valid (language p) ∧
      CompleteOn boundedFaces (language p) ∧
      CompleteOn agreement (language p) :=
  ⟨policy_count,fun p =>
    ⟨complete_domain (fun _ h => h.1.1) (fun _ h => h) p,
      complete_domain (fun _ h => h.1) (fun _ h => h.1) p,
      complete_domain (fun _ h => h) (fun _ h => h.1.1) p⟩⟩

theorem incident_faces {x : Word} (ok : Binary.valid x) :
    ∀ v, Flags.mass (fun i => (Binary.surface x).includes i v) =
      Flags.mass (Rim.byRows (Binary.surface x).includes v) := by
  classical
  obtain ⟨t,rfl,P,⟨row,eq,⟨r⟩⟩,valid⟩ := ok
  rw [Binary.surface_ok]
  have inc (i j) : t.includes i j ↔ P.uses (r.face i) (r.node j) := by
    rw [← r.uses,Table.includes,Table.atFace row eq]
    simp [Fin.val_inj]
  have adj (x y) : Rim.byRows t.includes x y ↔ P.adj (r.node x) (r.node y) := by
    rw [← Rim.byRows_eq valid]
    exact Rim.byRows_resp r.face r.node inc x y
  intro v
  have h : Flags.mass (fun i => t.includes i v) = Flags.mass (fun i => P.uses i (r.node v)) :=
    Fintype.card_congr (Equiv.subtypeEquiv r.face (fun i => inc i v))
  have k : Flags.mass (Rim.byRows t.includes v) = Flags.mass (P.adj (r.node v)) :=
    Fintype.card_congr (Equiv.subtypeEquiv r.node (adj v))
  exact h.trans ((VertexDecision.neighbors valid (r.node v)).symm.trans k.symm)

def boundedIncidence (x : Word) :=
  Binary.valid x ∧ (∀ i, Flags.mass ((Binary.surface x).includes i) ≤ 12) ∧
    ∀ v, Flags.mass (fun i => (Binary.surface x).includes i v) ≤ 25

theorem incidence_iff (x : Word) : boundedIncidence x ↔ boundedFaces x := by
  constructor
  · rintro ⟨h,a,b⟩
    exact ⟨h,a,fun v => (incident_faces h v).symm.trans_le (b v)⟩
  rintro ⟨h,a,b⟩
  exact ⟨h,a,fun v => (incident_faces h v).trans_le (b v)⟩

theorem all_64_incidence :
    Fintype.card Policy = 64 ∧
    ∀ p : Policy, CompleteOn boundedIncidence (language p) := by
  have eq : boundedIncidence = boundedFaces := funext fun x => propext (incidence_iff x)
  rw [eq]
  exact ⟨all_64_complete.1, fun p => (all_64_complete.2 p).2.1⟩

theorem exact_incidence {x : Word} (h : agreement x) :
    boundedIncidence x ∧ (∃ v, Flags.mass (fun i => (Binary.surface x).includes i v) = 25) := by
  obtain ⟨v,hv⟩ := h.2.1
  exact ⟨(incidence_iff x).mpr h.1,v,(incident_faces h.1.1 v).trans hv⟩

end
end VertexMachine.Universal
