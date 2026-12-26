import SingleCut.Walk
import ConvexUnfolding.Nets.Guards.DualForest

namespace Bridge.Root

open ConvexUnfolding.SectionI.H1Cert

variable {α : Type} {mem : α → Nat → Prop} {T : α → Prop}
variable {n : Nat} {kept : Nat → Nat → Prop}

def Cut (mem : α → Nat → Prop) (T : α → Prop) (kept : Nat → Nat → Prop)
    (a b : Nat) : Prop :=
  Dual.IntEdge mem T a b ∧ ¬ kept a b

structure Rooted (n : Nat) (E : Nat → Nat → Prop) : Prop where
  reaches : ∀ x, x < n → ∃ c, c < 3 ∧ SingleCut.Reach E x c
  separated : ∀ c d, c < 3 → d < 3 → SingleCut.Reach E c d → c = d

private inductive Leads (par : Nat → Nat) (r : Nat) : Nat → Prop where
  | stop : r < 3 → Leads par r r
  | up {x} : 3 ≤ x → Leads par r (par x) → Leads par r x

theorem ofRim (rim : Dual.RimRes mem n kept T) :
    Rooted n (Cut mem T kept) := by
  obtain ⟨par, ht, down, allCuts⟩ := rim
  have descend (k : Nat) (x : Nat) (xn : x < n) (hx : ht x ≤ k) :
      ∃ c, c < 3 ∧ SingleCut.Reach (Cut mem T kept) x c := by
    induction k generalizing x with
    | zero =>
      by_cases small : x < 3
      · exact ⟨x, small, .refl _⟩
      · have := (down x (by omega) xn).2.2.2
        omega
    | succ k ih =>
      by_cases small : x < 3
      · exact ⟨x, small, .refl _⟩
      · obtain ⟨parent, inside, gone, less⟩ := down x (by omega) xn
        obtain ⟨c, hc, path⟩ := ih (par x) parent (by omega)
        exact ⟨c, hc, .step ⟨inside, gone⟩ path⟩
  have keep {a b r : Nat} (edge : Cut mem T kept a b) (h : Leads par r b) :
      Leads par r a := by
    rcases allCuts a b edge.1 edge.2 with ⟨ha, _, ab⟩ | ⟨hb, _, ba⟩
    · exact .up ha (ab.symm ▸ h)
    · cases h with
      | stop small => omega
      | up _ hb' => exact ba ▸ hb'
  refine ⟨fun x xn => descend (ht x) x xn (Nat.le_refl _), ?_⟩
  intro c d hc hd path
  have back {a b : Nat} (walk : SingleCut.Reach (Cut mem T kept) a b)
      (endAt : Leads par d b) : Leads par d a := by
    induction walk with
    | refl => exact endAt
    | step e _ ih => exact keep e (ih endAt)
  cases back path (.stop hd) with
  | stop => rfl
  | up h _ => omega

theorem ofClaim (claim : Dual.Claim mem n T) (sym : Dual.Symm kept)
    (conn : Dual.Conn mem kept T) (forest : Dual.Forest mem kept T) :
    Rooted n (Cut mem T kept) :=
  ofRim (claim kept sym conn forest)

inductive Stacked (mem : α → Nat → Prop) : Nat → (α → Prop) → Prop where
  | base {T : α → Prop} (f : α)
      (vertices : ∀ u, mem f u ↔ u = 0 ∨ u = 1 ∨ u = 2)
      (one : ∀ g, T g ↔ g = f) : Stacked mem 3 T
  | add {n : Nat} {T T' : α → Prop} {f a b c : α} {i j k : Nat}
      (before : Stacked mem n T)
      (localStep : Dual.Good mem n T → Dual.StepGeom mem T T' f a b c i j k n) :
      Stacked mem (n+1) T'

theorem Stacked.invariant (history : Stacked mem n T) :
    Dual.Good mem n T ∧ Dual.Claim mem n T := by
  induction history with
  | base f vertices one =>
    exact ⟨Dual.base_good f vertices _ one, Dual.base_claim f _ one⟩
  | add _ localStep ih =>
    have h := localStep ih.1
    exact ⟨Dual.step_good h, Dual.step_claim h ih.2⟩

theorem Stacked.rooted (history : Stacked mem n T) (sym : Dual.Symm kept)
    (conn : Dual.Conn mem kept T) (forest : Dual.Forest mem kept T) :
    Rooted n (Cut mem T kept) :=
  ofClaim history.invariant.2 sym conn forest

theorem Stacked.rootedRelabel {β : Type} {mem' : β → Nat → Prop} {U : β → Prop}
    {σ : Nat → Nat} (history : Stacked mem n T)
    (matchFaces : Dual.Relabel mem mem' n σ T U)
    (sym : Dual.Symm kept) (conn : Dual.Conn mem' kept U) (forest : Dual.Forest mem' kept U) :
    Rooted n (Cut mem T (fun x y => kept (σ x) (σ y))) :=
  ofRim (Dual.transfer_rim history.invariant.1 history.invariant.2 matchFaces sym conn forest)

variable {E : Nat → Nat → Prop}

theorem Rooted.sep (h : Rooted n E) : ¬ SingleCut.Reach E 0 1 := by
  intro path
  exact Nat.zero_ne_one (h.separated 0 1 (by decide) (by decide) path)

theorem Rooted.two (h : Rooted n E)
    (noThird : ∀ x, 3 ≤ x → x < n → ¬ SingleCut.Reach E x 2)
    (x : Nat) (xn : x < n) (ne : x ≠ 2) :
    SingleCut.Reach E x 0 ∨ SingleCut.Reach E x 1 := by
  obtain ⟨c, hc, path⟩ := h.reaches x xn
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · exact .inl path
  · exact .inr path
  · by_cases small : x < 3
    · exact (ne (h.separated x 2 small (by decide) path)).elim
    · exact (noThird x (by omega) xn path).elim

end Bridge.Root
