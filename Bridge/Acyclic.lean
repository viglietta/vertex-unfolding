import SingleCut.Walk

namespace Bridge.Acyclic

open SingleCut

def adj (child parent : Nat → Nat) (es : List Nat) (a b : Nat) : Prop :=
  ∃ e ∈ es, (child e = a ∧ parent e = b) ∨ (child e = b ∧ parent e = a)

private def down (child parent : Nat → Nat) (es : List Nat) (a b : Nat) : Prop :=
  ∃ e ∈ es, child e = a ∧ parent e = b

variable {child parent rank : Nat → Nat} {es : List Nat} {a b s : Nat}

private theorem descend
    (unique : ∀ i ∈ es, ∀ j ∈ es, child i = child j → i = j)
    (sink : ∀ i ∈ es, child i ≠ s)
    (walk : Reach (adj child parent es) a b)
    (seen : Reach (down child parent es) a s) :
    Reach (down child parent es) b s := by
  induction walk with
  | refl => exact seen
  | @step x y z edge _ ih =>
    apply ih
    obtain ⟨i, hi, h | h⟩ := edge
    · cases seen with
      | refl => exact (sink i hi h.1).elim
      | step first tail =>
        obtain ⟨j, hj, cx, py⟩ := first
        have same := unique i hi j hj (h.1.trans cx.symm)
        subst j
        rw [← h.2, py]
        exact tail
    · exact .step ⟨i, hi, h⟩ seen

private theorem rank_le
    (older : ∀ e ∈ es, rank (parent e) < rank (child e))
    (path : Reach (down child parent es) a b) :
    rank b ≤ rank a := by
  induction path with
  | refl => exact Nat.le_refl _
  | step edge _ ih =>
    obtain ⟨i, hi, hc, hp⟩ := edge
    have h := older i hi
    rw [hc, hp] at h
    exact Nat.le_trans ih (Nat.le_of_lt h)

theorem forest (rank child parent : Nat → Nat) (es : List Nat)
    (older : ∀ e ∈ es, rank (parent e) < rank (child e))
    (unique : ∀ i ∈ es, ∀ j ∈ es, child i = child j → i = j) :
    ∀ e ∈ es, ¬ SingleCut.Reach (adj child parent (es.filter (fun j => j != e)))
      (child e) (parent e) := by
  intro e he walk
  let rest := es.filter (fun j => j != e)
  have sub : ∀ i ∈ rest, i ∈ es := fun _ hi => (List.mem_filter.mp hi).1
  have sink : ∀ i ∈ rest, child i ≠ child e := by
    intro i hi same
    have hne : i ≠ e := by simpa using (List.mem_filter.mp hi).2
    exact hne (unique i (sub i hi) e he same)
  have back : Reach (down child parent rest) (parent e) (child e) :=
    descend (fun i hi j hj => unique i (sub i hi) j (sub j hj)) sink walk (.refl _)
  have le := rank_le (rank := rank) (fun i hi => older i (sub i hi)) back
  exact Nat.not_le_of_lt (older e he) le

end Bridge.Acyclic
