import VertexDecision.HeadMatch

namespace VertexDecision.Trace.Build
open Lock.Plate

def span : RodKind → ℕ
  | .compare => 44
  | .hinge => 43
  | .bar => 16

abbrev Wire (r : RodKind) := Fin (span r)
abbrev Branch (r : RodKind) (l : Bool) := Wire r ⊕ Head r l

namespace Wire
variable {r : RodKind}

def pos (i : Wire r) : ℤ := 45-(i.val:ℤ)
def beginAt (r : RodKind) : Wire r := ⟨0,by cases r <;> decide⟩
def finishAt (r : RodKind) : Wire r := ⟨span r-1,by cases r <;> decide⟩
def prev (i : Wire r) : Option (Wire r) :=
  if h : i.val = 0 then none else some ⟨i.val-1,by omega⟩

theorem begin_pos (r : RodKind) : pos (beginAt r) = 45 := by rfl
theorem last_pos (r : RodKind) : pos (finishAt r) = r.start := by cases r <;> decide
theorem bounds (i : Wire r) : r.wire (pos i) := by
  cases r <;> unfold RodKind.wire pos <;> simp [RodKind.start,span] at * <;> omega

theorem inv {i j : Wire r} : prev i = some j ↔ i.val = j.val+1 := by
  unfold prev
  split <;> simp [Fin.ext_iff] <;> omega

theorem at_zero (i : Wire r) : prev i = none ↔ i = beginAt r := by
  unfold prev
  split <;> simp [Fin.ext_iff,beginAt] <;> omega

theorem inward {i j : Wire r} (e : prev i = some j) : r.inward (pos j) = .double := by
  rw [show pos j = pos i+1 by unfold pos; have := inv.mp e; omega]
  exact r.path (bounds i)

theorem last {i : Wire r} (e : i.val+1 ≥ span r) : i = finishAt r := by
  apply Fin.ext; unfold finishAt; simp only; omega

end Wire

namespace Branch
variable {r : RodKind} {l : Bool}

def start (r : RodKind) (l : Bool) : Branch r l := .inl (Wire.beginAt r)
def close (r : RodKind) (l : Bool) : Branch r l := .inl (Wire.finishAt r)
def tie (l : Bool) : Branch .hinge l := .inr (Head.hingeLink l)

def parent : Branch r l → Option (Branch r l)
  | .inl i => (Wire.prev i).map Sum.inl
  | .inr i => some ((Head.prev i).elim (close r l) Sum.inr)

def rank : Branch r l → ℕ
  | .inl i => i.val
  | .inr i => span r + (Head.row i).rank

def enter : Branch r l → Socket
  | .inl _ => .face .top
  | .inr i => (Head.row i).into

def leave : Branch r l → Socket
  | .inl _ => .face .bottom
  | .inr i => (Head.row i).fromSide

def desc (h m : ℝ) (long : Bool) : Branch r l → Descriptor
  | .inl i => .tile (r.inward (Wire.pos i)) .plain .single .plain
  | .inr i => Head.desc h m long i

theorem ok {h m : ℝ} (rise : |h| ≤ 1/10) (skew : |m| ≤ 1) (long : Bool) (i : Branch r l) :
    (desc h m long i).admissible := by
  cases i
  · exact RodKind.allowed _ _
  · exact Head.admissible _ rise skew

theorem root (i : Branch r l) : parent i = none ↔ i = start r l := by
  cases i <;> simp [parent,start,Wire.at_zero]

theorem child {i j : Branch r l} (e : parent i = some j) : rank j < rank i := by
  cases i with
  | inl a =>
    simp [parent] at e
    obtain ⟨b,d,rfl⟩ := e
    simp only [rank,Wire.inv.mp d]
    omega
  | inr a =>
    simp only [parent] at e
    cases h : Head.prev a with
    | none =>
      rw [h] at e
      obtain rfl := (Option.some.inj e).symm
      change (Wire.finishAt r).val < span r + (Head.row a).rank
      exact lt_of_lt_of_le (Wire.finishAt r).isLt (Nat.le_add_right _ _)
    | some b =>
      rw [h] at e
      obtain rfl := (Option.some.inj e).symm
      exact Nat.add_lt_add_left (Head.child_rank a h) _

theorem matched {i j : Branch r l} (h m : ℝ) (long : Bool) (e : parent i = some j) :
    Matched (desc h m long j) (desc h m long i) (leave i) (enter i) := by
  cases i with
  | inl a =>
    simp [parent] at e
    obtain ⟨b,d,rfl⟩ := e
    rw [desc,Wire.inward d]
    exact ⟨rfl,rfl,by change true ≠ false; decide⟩
  | inr a =>
    have t := Head.pairing a h m long
    unfold Head.above at t
    rw [parent] at e
    cases w : Head.prev a <;> rw [w] at t e <;> obtain rfl := (Option.some.inj e).symm
    · simpa [desc,close,Wire.last_pos,terminal,leave,enter] using t
    · exact t

theorem prev_wire {i : Head r l} {j : Wire r}
    (e : parent (.inr i) = some (.inl j)) :
    Head.prev i = none ∧ j = Wire.finishAt r := by
  simp only [parent,close] at e
  cases w : Head.prev i <;> rw [w] at e <;> simp_all [Option.elim,eq_comm]

theorem prev_head {i j : Head r l} :
    parent (.inr i) = some (.inr j) ↔ Head.prev i = some j := by
  simp only [parent,close]
  cases Head.prev i <;> simp [Option.elim]

theorem reserved {i : Branch .hinge l} : leave i ≠ .tail ∧ enter i ≠ .tail := by
  cases i
  · simp [leave,enter]
  · exact Head.reserved _

theorem clear {i j : Branch r l} (e : parent i = some j) : leave i ≠ enter j := by
  rcases i with a|a
  · obtain ⟨b,_,rfl⟩ := (by simpa [parent] using e :
      ∃ b, Wire.prev a = some b ∧ Sum.inl b = j)
    simp [leave,enter]
  rcases j with b|b
  · simp [leave,enter,Head.root_socket _ (prev_wire e).1]
  · exact Head.clear _ _ (prev_head.mp e)

private theorem mixes {i : Head r l} {a : Wire r}
    (e : parent (.inr i) = parent (.inl a)) : False := by
  have h : parent (.inr i) ≠ none := by simp [parent]
  rw [e] at h
  rw [parent] at h
  cases w : Wire.prev a <;> rw [w] at h
  · exact h rfl
  · rw [parent,w] at e
    have k := (prev_wire e).2
    have t := Wire.inv.mp w
    rw [k] at t
    simp only [Wire.finishAt] at t
    omega

theorem no_repeat {i j : Branch r l} (e : parent i = parent j) (v : leave i = leave j) :
    i=j := by
  rcases i with a|a <;> rcases j with b|b
  · cases h : Wire.prev b with
    | none =>
      have f := (Wire.at_zero b).mp h
      have g := (root (.inl a : Branch r l)).mp (by rw [e,parent,h]; rfl)
      rwa [f]
    | some c =>
      simp [parent,h] at e
      rw [Wire.inv] at e h
      exact congrArg Sum.inl (Fin.ext (e.trans h.symm))
  · exact (mixes e.symm).elim
  · exact (mixes e).elim
  · apply congrArg Sum.inr
    apply Head.no_repeat
    refine Prod.ext ?_ v
    cases w : Head.prev b with
    | none =>
      exact ((prev_wire (j := Wire.finishAt r) (by rw [e,parent,w]; rfl)).1.trans w.symm)
    | some c =>
      exact (prev_head.mp (e.trans (prev_head.mpr w))).trans w.symm

def extra : Branch r l → Bool
  | .inl _ => false
  | .inr i => Head.reserve i

theorem end_only {i : Branch r l} (h : extra i = true) : r = .hinge := by
  cases i
  · contradiction
  · exact (Head.ending _ h).1

theorem at_tie {i : Branch .hinge l} (h : extra i = true) : i = tie l := by
  cases i
  · contradiction
  · exact congrArg Sum.inr (Fin.ext (Head.ending _ h).2)

theorem next (a : Wire r) (l : Bool) :
    ∃ j : Branch r l, parent j = some (.inl a) ∧ leave j = .face .bottom := by
  by_cases e : a.val+1 < span r
  · let b : Wire r := ⟨a.val+1,e⟩
    exact ⟨.inl b,by rw [parent,Wire.inv.mpr (show b.val = a.val+1 by rfl)]; rfl,rfl⟩
  · obtain ⟨b,h⟩ := Head.one_root r l
    exact ⟨.inr b,by rw [parent,h,Wire.last (le_of_not_gt e)]; rfl, Head.root_socket _ h⟩

theorem complete (i : Branch r l) (h m : ℝ) (long : Bool) (s : Socket)
    (e : (desc h m long i).occupied s = true) :
    s = enter i ∨ (extra i = true ∧ s = .tail) ∨
       ∃ j : Branch r l, parent j = some i ∧ leave j = s := by
  cases i with
  | inl a =>
    cases s with
    | face w =>
      cases w
      · exact .inl rfl
      · exact .inr (.inr (next a l))
      · contradiction
      · contradiction
    | _ => contradiction
  | inr a =>
    rcases Head.complete a h m long s e with u|v|⟨j,t,y⟩
    · exact .inl u
    · exact .inr (.inl v)
    · exact .inr (.inr ⟨.inr j,prev_head.mpr t,y⟩)

end Branch
end VertexDecision.Trace.Build
