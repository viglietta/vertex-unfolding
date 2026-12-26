import VertexDecision.RecordPeak

namespace VertexDecision.DiskSection.Alg
open Flare
variable {A B D E F V : Type} [DecidableEq D] [DecidableEq E] {n m : ℕ}

def Denominators (m : ℕ) (p : P) : Prop :=
  p.1.den ≤ 2^m ∧ p.2.1.den ≤ 2^m ∧ p.2.2.den ≤ 2^m

theorem small_den {p : P} (h : SmallRat3 m (embed p)) : Denominators m p :=
  ⟨(canon_bound h.1).2,(canon_bound h.2.1).2,(canon_bound h.2.2).2⟩

theorem peak_den {p : T} (h : triPeak p ≤ 2^m) : Denominators m (output p) := by
  have q (x : Q) (b : x.peak ≤ 2^m) : x.val.den ≤ 2^m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans b
  exact ⟨q _ ((le_max_left _ _).trans h),
    q _ (((le_max_left _ _).trans (le_max_right _ _)).trans h),
    q _ (((le_max_right _ _).trans (le_max_right _ _)).trans h)⟩

theorem Printer.den (a : Printer D E) (h : a.PeakBound) (d : D) (u : Option Index)
    (m0 : 703*(a.limit+16) ≤ m) : Denominators m (a.point d u) := by
  let j := (a.frames d).seam a.rows
  let k := a.index d
  have p : 2^(703*(a.limit+16)) ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) m0
  cases u with
  | none => exact peak_den (((h d).2 0 j k).2.1.trans p)
  | some i => exact peak_den (((h d).2 i j k).1.trans p)

def factor (p : P) := p.1.den*p.2.1.den*p.2.2.den

theorem partialProducts (x : V → P) (b : ∀ v, Denominators m (x v)) (xs : List V) :
    (xs.map (factor ∘ x)).prod ≤ 2^(m*(xs.length*3)) := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,
      show m*((xs.length+1)*3) = m+m+m+m*(xs.length*3) by ring,pow_add,pow_add _ (m+m),pow_add]
    have e := b v
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul e.1 e.2.1) e.2.2) ih

namespace Data
variable [DecidableEq A] [DecidableEq B]

def Clearing (a : Data A B D E F) (vs : List (A ⊕ B)) (l : ℕ) : Prop :=
  let x := a.printer.install a.pos
  ∀ xs : List (Site A B D), xs.Sublist (a.names vs) →
    (xs.map (fun v => (x v).1.den*(x v).2.1.den*(x v).2.2.den)).prod ≤ 2^l

theorem clearing (a : Data A B D E F) (vs : List (A ⊕ B))
    (h : a.printer.PeakBound) (v : ∀ x, SmallRat3 m (embed (a.pos x)))
    (u : 703*(a.printer.limit+16) ≤ m) (b : (a.names vs).length ≤ n) :
    a.Clearing vs (m*(n*3)) := by
  have z (x : Site A B D) : Denominators m (a.printer.install a.pos x) := by
    rcases x with (r|⟨d,i⟩)|p
    · exact small_den (v (.inl r))
    · exact a.printer.den h d i u
    · exact small_den (v (.inr p))
  intro xs e
  exact (partialProducts _ z xs).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (e.length_le.trans b))))

end Data
end VertexDecision.DiskSection.Alg
