import VertexDecision.UniversalDistanceGrid
import VertexDecision.UniversalWriteStrict

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

abbrev RegionId := Node ⊕ Slot × Fin 8

inductive Band (L : ℕ)
  | bay (z : Slot) (i : Fin 8)
  | pad (v : Node) (k : Pt) (tile : k ∈ carrier L designs v)
  | wire (p : Port) (use : p.Used L) (k : ℤ) (lo : 0 ≤ k) (hi : k ≤ 46)

variable {L : ℕ} {S T : Set V2} {A B : Band L}

def Band.atGroup (g : RegionId) : Band L → Prop
  | .bay z i => g = .inr (z,i)
  | .pad v _ _ => g = .inl v
  | .wire p _ _ _ _ => g = .inl p.owns ∨ g = .inr (p.slot,p.num)

def Band.fits (S : Set V2) : Band L → Prop
  | .bay z i => Box (focus z i) 82 S
  | .pad _ k _ => Box (center k) 9 S
  | .wire p _ k _ _ => Box (center (p.point k)) 32 S

theorem collision (a : A.fits S) (b : B.fits T)
    (joint : ¬ Disjoint (convexHull ℝ S) (convexHull ℝ T)) :
    ∃ g, A.atGroup g ∧ B.atGroup g := by
  cases A <;> cases B <;> simp only [Band.atGroup,Band.fits] at a b ⊢
  · rename_i z i w j
    have h : z=w ∧ i=j := by
      by_contra! ne
      exact joint (different (or_iff_not_imp_left.mpr (fun k => ne (not_not.mp k)))
        (a.mono (by norm_num)) (b.mono (by norm_num)))
    exact ⟨_,rfl,by rw [h.1,h.2]⟩
  · rename_i _ _ _ _ e
    exact (joint (pad_center e b a).symm).elim
  · rename_i z i p _ _ l r
    have h : z=p.slot ∧ i=p.num := by
      by_contra! ne
      exact joint (different (or_iff_not_imp_left.mpr (fun k => ne (not_not.mp k)))
        (a.mono (by norm_num)) (cable l r b))
    exact ⟨_,rfl,.inr (by rw [h.1,h.2])⟩
  · rename_i _ _ e _ _
    exact (joint (pad_center e a b)).elim
  · rename_i v _ k w _ l
    have h : v=w := by by_contra ne; exact joint (pad_pad k l a b ne)
    exact ⟨_,rfl,by rw [h]⟩
  · rename_i v _ e p u _ l r
    have h : v=p.owns := by by_contra ne; exact joint (pad_wire e u l r a b ne)
    exact ⟨_,rfl,.inl (by rw [h])⟩
  · rename_i p _ _ l r z i
    have h : z=p.slot ∧ i=p.num := by
      by_contra! ne
      exact joint (different (or_iff_not_imp_left.mpr (fun k => ne (not_not.mp k)))
        (b.mono (by norm_num)) (cable l r a)).symm
    exact ⟨_,.inr (by rw [← h.1,← h.2]),rfl⟩
  · rename_i p u _ l r v _ e
    have h : v=p.owns := by by_contra ne; exact joint (pad_wire e u l r b a ne).symm
    exact ⟨_,.inl (by rw [← h]),rfl⟩
  rename_i p _ _ l r q _ _ j k
  have h : p.slot=q.slot ∧ p.num=q.num := by
    by_contra! ne
    exact joint (different (or_iff_not_imp_left.mpr (fun k => ne (not_not.mp k)))
      (cable l r a) (cable j k b))
  exact ⟨_,.inr rfl,.inr (by rw [h.1,h.2])⟩

theorem local_clearance {F : Type} (bands : F → Band L) (pieces : F → Set V2)
    (fit : ∀ i, (bands i).fits (pieces i)) (allow : F → F → Prop)
    (check : ∀ g i j, (bands i).atGroup g → (bands j).atGroup g →
      Disjoint (convexHull ℝ (pieces i)) (convexHull ℝ (pieces j)) ∨ allow i j) :
    ∀ i j, Disjoint (convexHull ℝ (pieces i)) (convexHull ℝ (pieces j)) ∨ allow i j := by
  intro i j
  by_cases h : Disjoint (convexHull ℝ (pieces i)) (convexHull ℝ (pieces j))
  · exact .inl h
  obtain ⟨g,a,b⟩ := collision (fit i) (fit j) h
  exact check g i j a b

end VertexDecision.Universal.Distance
