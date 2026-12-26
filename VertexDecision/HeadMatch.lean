import VertexDecision.Heads

namespace VertexDecision.Trace.Build
open Lock.Plate

def styles (a b : Descriptor) : Prop :=
  (∀ p, a.label p = b.label p) ∧ a.tip = b.tip ∧ a.tail = b.tail

theorem styles.occ {a b : Descriptor} (h : styles a b) (s : Socket) : a.occupied s = b.occupied s := by
  cases s <;> simp [Descriptor.occupied,Descriptor.bonded,h.1,h.2.1,h.2.2]

theorem styles.matching {a b c d : Descriptor} (h : styles a b) (g : styles c d)
    {s t : Socket} (m : Matched b d s t) : Matched a c s t := by
  cases s <;> cases t <;> simp only [Matched,Descriptor.bonded,Descriptor.owns,h.1,g.1,h.occ,g.occ] at m ⊢
    <;> exact m

instance matchedDec (a b : Descriptor) (s t : Socket) : Decidable (Matched a b s t) := by
  cases s <;> cases t <;> simp only [Matched] <;> infer_instance

def sockets : List Socket :=
  [.face .bottom,.face .top,.face .left,.face .right,.tip,.tail]

theorem every (s : Socket) : s ∈ sockets := by
  cases s with
  | face w => cases w <;> decide
  | _ => decide

def terminal (r : RodKind) : Descriptor :=
  .tile (r.inward r.start) .plain .single .plain

namespace Head
variable {r : RodKind} {l : Bool} {h m : ℝ} {long : Bool}

theorem same (i : Head r l) (h m : ℝ) (long : Bool) :
    styles (desc h m long i) (profile 0 0 i) := by
  cases r
  · exact ⟨by intro p; cases p <;> rfl,rfl,rfl⟩
  · simp only [desc,profile]
    split_ifs <;> exact ⟨fun _ => rfl,rfl,rfl⟩
  · simp only [desc,profile]
    split_ifs <;> exact ⟨fun _ => rfl,rfl,rfl⟩

theorem admissible (i : Head r l) (rise : |h| ≤ 1/10) (slope : |m| ≤ 1) :
    (desc h m long i).admissible := by
  cases r
  · change |if l then 0 else h| ≤ 1/10 ∧ |m| ≤ 1
    refine ⟨?_,slope⟩
    split
    · norm_num
    · exact rise
  · simp only [desc,profile]
    split_ifs with e
    · exact arm_allowed ⟨i.val,e⟩
    all_goals trivial
  · simp only [desc,profile]
    split_ifs with e
    · exact cradle_allowed (!l) ⟨i.val,e⟩
    all_goals trivial

def above (i : Head r l) (h m : ℝ) (long : Bool) : Descriptor :=
  match prev i with
  | some j => desc h m long j
  | none => terminal r

theorem pairing (i : Head r l) (h m : ℝ) (long : Bool) :
    Matched (above i h m long) (desc h m long i) (row i).fromSide (row i).into := by
  have valid : ∀ r l, ∀ j : Head r l,
      Matched (((prev j).map (profile 0 0)).getD (terminal r))
        (profile 0 0 j) (row j).fromSide (row j).into := by
    intro r l
    cases r <;> cases l <;> decide
  refine styles.matching ?_ (same i h m long) (valid _ _ i)
  unfold above
  cases prev i with
  | none => exact ⟨fun _ => rfl,rfl,rfl⟩
  | some j => exact same j h m long

def inUse (i : Head r l) (s : Socket) : Bool :=
  decide (s = (row i).into) || (reserve i && decide (s = .tail)) ||
    (List.finRange (size r l)).any (fun j => decide (plug j = (some i,s)))

set_option maxHeartbeats 1000000 in
theorem complete (i : Head r l) (h m : ℝ) (long : Bool) (s : Socket)
    (e : (desc h m long i).occupied s = true) :
    s = (row i).into ∨ (reserve i = true ∧ s = .tail) ∨
       ∃ j : Head r l, prev j = some i ∧ (row j).fromSide = s := by
  have valid : ∀ r l, ∀ j : Head r l,
      sockets.all (fun s => (profile 0 0 j).occupied s == inUse j s) = true := by
    intro r l
    cases r <;> cases l <;> decide
  have u := List.all_eq_true.mp (valid _ _ i) s (every s)
  rw [(same i h m long).occ,beq_iff_eq.mp u] at e
  simpa [inUse,plug,or_assoc] using e

theorem ending (j : Head r l) (e : reserve j = true) :
    r = .hinge ∧ j.val = 8 := by simpa [reserve] using e

theorem one_root (r : RodKind) (l : Bool) : ∃ i : Head r l, prev i = none := by
  cases r <;> cases l <;> decide

end Head
end VertexDecision.Trace.Build
