import VertexDecision.UniversalShearAxis

noncomputable section
namespace VertexDecision.Universal.Shear
open Flare Cap Cap.Pins Tilt Scan

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} {P Q : A.Ancestry} {C M : R → P2}
    {n : ℕ} {z : U → ℝ}

private theorem points_apart (P : A.Ancestry) {x : U} (e : x ≠ P.root) :
    P.entry x ≠ P.port x := by
  intro q
  have k := congrArg A.owner q
  rw [P.host,P.source] at k
  exact (P.before x e).ne (congrArg P.depth k.symm)

private theorem other_entry (Q : A.Ancestry) {x : U} (ne : x ≠ P.root) :
    (∃ y, y ≠ Q.root ∧ Q.entry y = P.entry x ∧ Q.port y = P.port x) ∨
    (∃ y, y ≠ Q.root ∧ Q.entry y = P.port x ∧ Q.port y = P.entry x) := by
  obtain ⟨i,ex⟩ := A.pair _ _ (points_apart P ne) (P.joint x)
  obtain ⟨y,ny,ey⟩ := Q.cover i
  rcases ex with ⟨l,r⟩|⟨l,r⟩ <;> rcases ey with ⟨p,q⟩|⟨p,q⟩
  · exact .inl ⟨y,ny,p.trans l.symm,q.trans r.symm⟩
  · exact .inr ⟨y,ny,p.trans r.symm,q.trans l.symm⟩
  · exact .inr ⟨y,ny,p.trans r.symm,q.trans l.symm⟩
  exact .inl ⟨y,ny,p.trans l.symm,q.trans r.symm⟩

theorem same_entry (root : P.root = Q.root) (x : U) (ne : x ≠ P.root) :
    Q.entry x = P.entry x ∧ Q.port x = P.port x := by
  generalize h : P.depth x = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases other_entry Q ne with ⟨y,_,e,p⟩|⟨y,t,e,_⟩
    · have k := congrArg A.owner e
      rw [P.host,Q.host] at k
      subst y
      exact ⟨e,p⟩
    have k := congrArg A.owner e
    rw [P.source,Q.host] at k
    subst y
    have prev : P.prev x ≠ P.root := by rwa [root]
    have eq := ih _ ((P.before x ne).trans_eq h) _ prev rfl
    have f := points_apart P prev
    have z : P.port (P.prev x) = P.entry x := by
      have j := eq.1.symm.trans e
      exact A.plates.one_other f (j.symm ▸ (points_apart P ne).symm)
        (P.joint _) (by rw [j]; exact (P.joint x).symm)
    have r := congrArg A.owner z
    rw [P.source,P.host] at r
    have d := P.before (P.prev x) prev
    rw [r] at d
    exact ((P.before x ne).asymm d).elim

theorem transfer (root : P.root = Q.root) (proto : Prototype P M z) :
    Prototype Q M z := by
  refine ⟨proto.faces,?_,proto.width,proto.span⟩
  intro v h x hx ne
  have k : v ≠ P.root := by rwa [root]
  rw [(same_entry root v k).1] at ne ⊢
  exact proto.incoming v k x hx ne

end VertexDecision.Universal.Shear
