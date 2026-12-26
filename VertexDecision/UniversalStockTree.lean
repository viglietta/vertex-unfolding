import VertexDecision.UniversalStockFit

noncomputable section
namespace VertexDecision.Universal.Stock.Built
open Flare Tilt Ten Connector Branches
variable {m : ℕ} {L : ℚ} {a : ℕ → Turn} {p q : Piece m}

def join (L : ℚ) (m : ℕ) (a : ℕ → Turn) (e : Tie m) :=
  draw L m a ((graph m).right e) (real2 (incoming L m e))

def legal (L : ℚ) (m : ℕ) (a : ℕ → Turn) (p q : Piece m) :=
  Disjoint (region L m a p) (region L m a q) ∨
    ∃ e : Tie m, (((graph m).left e = p ∧ (graph m).right e = q) ∨
      ((graph m).left e = q ∧ (graph m).right e = p)) ∧
      region L m a p ∩ region L m a q = {join L m a e}

theorem legal.symm (h : legal L m a p q) : legal L m a q p := by
  rcases h with h|⟨e,k,i⟩
  · exact Or.inl h.symm
  exact Or.inr ⟨e,k.symm,(Set.inter_comm ..).trans i⟩

theorem atTie (s : Fit L m a) (j : Bool) (i : Fin (m+3)) :
    join L m a (some (j,i)) = Opening.layout m L a false j (i.val+1) 0 := by
  rw [join,← pin s]
  change Opening.layout m L a false j i.val (real2 (attachment L j m i.val)) = _
  rw [pinned,s.anchors _ _ _ (by omega)]

theorem toBase (s : Fit L m a) (j : Bool) (i : Fin (m+3)) :
    legal L m a (.inr (j,i)) (.inl false) := by
  by_cases h : i.val+1 = m+3
  · refine .inr ⟨some (j,i),.inl ⟨rfl,?_⟩,?_⟩
    · change node m j (i.val+1) = _
      simp [node,h]
    rw [row s,fixed,atTie s,← s.common false j,h]
    simpa only [h] using s.hinge false j i.val (by omega)
  left
  rw [row s,fixed,← s.common false j]
  exact s.apart false j i.val (m+3) (by omega) le_rfl

theorem toDock (s : Fit L m a) (j : Bool) (i : Fin (m+3)) :
    legal L m a (.inr (j,i)) (.inl true) := by
  left
  rw [row s,cover]
  exact s.remote false j i.val false (by omega)

theorem nearby (s : Fit L m a) (j : Bool) (i k : Fin (m+3)) (b : i < k) :
    legal L m a (.inr (j,i)) (.inr (j,k)) := by
  by_cases h : i.val+1 = k.val
  · refine .inr ⟨some (j,i),.inl ⟨rfl,?_⟩,?_⟩
    · change node m j (i.val+1) = _
      simp [node,h,k.isLt]
    rw [row s,row s,atTie s,← h]
    exact s.hinge false j i.val (by omega)
  left
  rw [row s,row s]
  exact s.apart false j _ _ (by omega) (by omega)

theorem joint (s : Fit L m a) : legal L m a (.inl false) (.inl true) := by
  refine .inr ⟨none,.inl ⟨rfl,rfl⟩,?_⟩
  rw [fixed,cover,s.pin false]
  simp [join,graph,incoming,Opening.side,draw,real2]
  rfl

theorem clean (s : Fit L m a) (e : p ≠ q) : legal L m a p q := by
  rcases p with (_|_)|⟨j,i⟩ <;> rcases q with (_|_)|⟨b,k⟩
  · exact (e rfl).elim
  · exact joint s
  · exact (toBase s b k).symm
  · exact (joint s).symm
  · exact (e rfl).elim
  · exact (toDock s b k).symm
  · exact toBase s j i
  · exact toDock s j i
  by_cases g : j = b
  · subst b
    rcases lt_trichotomy i k with h|h|h
    · exact nearby s j i k h
    · exact (e (by rw [h])).elim
    exact (nearby s j k i h).symm
  left
  rw [row s,row s]
  exact s.cross _ _ _ _ _ _ (by omega) (by omega) (.inr g)

end VertexDecision.Universal.Stock.Built
