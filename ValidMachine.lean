import ValidSphere
import ValidRows
import VertexCanonical
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR Flare Flare.Sections Relation

namespace VertexMachine.Check
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

def inspectOutput (m : Machine) : Machine :=
  ⟨m.states,m.start,fun q s =>
    match m.code q s with
    | .halt _ => .halt (decide (s = .bit true))
    | .step a b r => .step a b r⟩

theorem inspect_run (m : Machine) (n : ℕ) (q : Fin (m.states+1)) (t u : Tape)
    (h : run m n ⟨q,t⟩ = some (true,u)) :
    run (inspectOutput m) n ⟨q,t⟩ = some (decide (u.read = .bit true),u) := by
  induction n generalizing q t with
  | zero => contradiction
  | succ n ih =>
    rw [run] at h ⊢
    cases e : m.code q t.read with
    | halt b =>
      simp only [e,Option.some.injEq,Prod.mk.injEq] at h
      rw [h.2.symm]
      simp [inspectOutput,e]
    | step a b r =>
      rw [e] at h
      simpa only [inspectOutput,e] using ih r ((t.write a).move b) h

theorem first_bit (t : Tape) (b : Bool) (h : t.output = [b]) :
    decide (t.read = .bit true) = b := by
  obtain ⟨l,r⟩ := t
  cases r with
  | nil => contradiction
  | cons s r =>
    cases s with
    | blank | sep => contradiction
    | bit p =>
      simp only [Tape.output,Tape.bits,List.cons.injEq] at h
      simp [Tape.read,h.1]

theorem Test.inP {L : Language} (h : Test id L) : InP L := by
  obtain ⟨m,c,k,p⟩ := h.bit.done
  have r (x : Word) : ∃ n t, n ≤ powerBound c k x.length ∧
      runInput (inspectOutput m) n x = some (decide (L x),t) := by
    obtain ⟨n,t,b,y,q⟩ := p x
    refine ⟨n,t,b,?_⟩
    rw [← first_bit t (decide (L x)) q]
    exact inspect_run m n m.start _ t y
  refine ⟨inspectOutput m,⟨c,k,fun x => ?_⟩,fun x => ?_⟩
  · obtain ⟨n,t,b,e⟩ := r x
    exact ⟨n,_,t,b,e⟩
  obtain ⟨n,t,_,e⟩ := r x
  constructor
  · intro d
    exact ⟨n,t,by simpa only [decide_eq_true d] using e⟩
  rintro ⟨a,b,v⟩
  exact of_decide_eq_true (congrArg Prod.fst
    (run_deterministic _ (initial (inspectOutput m) x) e v))

theorem lengthsT : Test Binary.table (fun t =>
    ∀ i : t.Faces, (t.rows.get i).length = Flags.mass (t.includes i)) := by
  have h : readTable Binary.table id := Fast.self _
  apply h.faces.all
  intro B u m i e p
  have r := h.via m e
  exact Test.num (listLen (fetch skipN.list (whole r.rows) i p)) (r.sides (f:=i) p)

theorem cleanT : Test Binary.table Clean := by
  have range : Test Binary.table
      (fun t => ∀ r ∈ t.rows, ∀ i ∈ r, i < t.coordinates.length) :=
    Test.ofBit in_range (by simp)
  refine (range.and lengthsT).iff fun t => ?_
  rw [in_range_iff,Clean,forall_and]

theorem tightT : Test Binary.table (fun t =>
    ∃ v, Flags.mass (fun i => t.includes i v) = 25) := by
  have h : readTable Binary.table id := Fast.self _
  apply h.verts.some
  intro B u m v e p
  exact Test.num ((h.via m e).incident (i:=v) p) (Len.const 25)

theorem tableT : Test Binary.table Table.valid := by
  have h : readTable Binary.table id := Fast.self _
  exact (cleanT.and h.sphereT).iff fun x => (valid_iff_clean x).symm

theorem validT : Test id Binary.valid := check_table (p:=Table.valid) tableT.bit

theorem restrictedT : Test id (fun x => Binary.valid x ∧ readTable.Restricted (Binary.surface x)) := by
  have h : readTable Binary.table id := Fast.self _
  have s := check_table (p:=fun t => Table.valid t ∧ readTable.Restricted t)
    (tableT.and h.restricted).bit
  refine Test.ofBit s fun x => ?_
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨t,rfl,v,k⟩
    rw [Binary.surface_ok]
    exact ⟨⟨t,rfl,v⟩,k⟩
  rintro ⟨⟨t,rfl,v⟩,k⟩
  rw [Binary.surface_ok] at k
  exact ⟨t,rfl,v,k⟩

end
end VertexMachine.Check
