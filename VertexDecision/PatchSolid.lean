import VertexDecision.RimClip
import VertexDecision.PatchIncidence
import VertexDecision.Separation

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Filter _root_.Topology

abbrev Facet := Fin 6 ⊕ Row

def contains : Facet → Socket → Prop
  | .inl i, x => crossing i x
  | .inr m, x => base x = .inr m

instance (i : Facet) (x : Socket) : Decidable (contains i x) := by
  cases i <;> unfold contains <;> infer_instance

def label (m : Row) : Facet := .inl ⟨m.val,by omega⟩

theorem incidence : ∀ m x, contains (label m) x ↔ x ∈ cycle m := by decide

def member (m : Row) (x : Socket) : Prop := x ∈ cycle m
def cells (v : Socket → V3) := FaceOn v member

set_option maxHeartbeats 1600000 in
theorem distinguishes : ∀ x y, x ≠ y → ∃ i, contains i x ∧ ¬contains i y := by decide

theorem outside : ∀ i, ∃ x, ¬contains (label i) x := by decide

theorem beyond : ∀ i j, i ≠ j → ∃ x, x ∈ cycle j ∧ x ∉ cycle i := by decide

set_option maxHeartbeats 1700000 in
theorem supports (i : Row) (x y : Socket) (h : step i x y) :
    ∃ j, contains j x ∧ contains j y ∧
      ∀ w ∈ cycle i, w ≠ x → w ≠ y → ¬contains j w := by
  have test : ∀ m, (darts (cycle m)).all (fun e => decide (∃ j,
      contains j e.1 ∧ contains j e.2 ∧
      ∀ w ∈ cycle m, w ≠ e.1 → w ≠ e.2 → ¬contains j w)) = true := by decide
  have hit := test i
  simp only [List.all_eq_true,decide_eq_true_eq] at hit
  rcases h with h|h
  · exact hit (x,y) h
  · obtain ⟨j,a,b,c⟩ := hit (y,x) h
    exact ⟨j,b,a,fun q m n k => c q m k n⟩

structure Certified (v : Socket → V3) : Prop where
  planes : ∀ i : Facet, ∃ l : Form, ∀ x, Frame.Fits l (v x) (contains i x)

namespace Frame
variable (f : Frame) (t : Cuts) {r : Rates}

theorem certified (pos : ∀ m i, 0 < r m i) :
    ∀ᶠ d in 𝓝 (0:ℝ), 0 < d → Certified (f.tip t r d) := by
  have short : ∀ᶠ d in 𝓝 (0:ℝ), ∀ m i, r m i*d < 1 := by
    refine eventually_all.mpr fun m => eventually_all.mpr fun i => ?_
    exact (show Continuous (fun d => r m i*d) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simp)
  filter_upwards [short,f.away t pos] with d small rest hd
  constructor
  rintro (i|m)
  · exact ⟨_,f.fits_old t (fun m i => ⟨mul_pos (pos m i) hd,small m i⟩) i⟩
  refine ⟨f.probe t r m d,fun x => ⟨?_,rest m x⟩⟩
  rcases x with i|⟨n,j⟩
  · intro eq
    contradiction
  · intro eq
    change (Sum.inr n : Knot) = .inr m at eq

    rw [Sum.inr.inj eq]
    exact f.probe_at_mark t pos m j d

theorem certified_rational (K : Subfield ℝ) (pos : ∀ m i, 0 < r m i) :
    ∃ d : ℝ, 0 < d ∧ d ∈ K ∧ Certified (f.tip t r d) := by
  obtain ⟨d,hd,k,h⟩ := Cell.choose_small K (f.certified t pos)
  exact ⟨d,hd,k,h hd⟩

end Frame

namespace Certified
variable {v : Socket → V3} (h : Certified v)
include h

theorem distinct : Function.Injective v := by
  intro x y e
  by_contra ne
  obtain ⟨i,a,b⟩ := distinguishes x y ne
  obtain ⟨l,p⟩ := h.planes i
  exact ((p y).2 b).ne' (e ▸ (p x).1 a)

theorem flat (i : Row) : Separation.FlatFace {x | cells v i x} := by
  obtain ⟨l,p⟩ := h.planes (label i)
  obtain ⟨z,b⟩ := outside i
  refine ⟨l,?_,v z,((p z).2 b).ne'⟩
  rintro _ ⟨x,a,rfl⟩
  exact (p x).1 ((incidence _ _).mpr a)

theorem convex (i : Row) (x y : Socket) (s : step i x y) :
    ∃ l : Form, l.atPt (v x) = 0 ∧ l.atPt (v y) = 0 ∧
      ∀ w ∈ cycle i, w ≠ x → w ≠ y → 0 < l.atPt (v w) := by
  obtain ⟨j,a,b,c⟩ := supports i x y s
  obtain ⟨l,p⟩ := h.planes j
  exact ⟨l,(p x).1 a,(p y).1 b,fun w m e k => (p w).2 (c w m e k)⟩

theorem separates (i j : Row) : Separated (cells v i) (cells v j) := by
  obtain ⟨l,p⟩ := h.planes (label j)
  refine ⟨l,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    by_cases e : contains (label j) x
    · exact ⟨((p x).1 e).ge,fun _ => ⟨_,(incidence _ _).mp e,rfl⟩⟩
    · exact ⟨((p x).2 e).le,fun k => (((p x).2 e).ne' k).elim⟩
  · rintro _ ⟨x,a,rfl⟩
    exact ((p x).1 ((incidence _ _).mpr a)).le

theorem proper (i j : Row) (x : V3) (a : Hull (cells v i) x) (b : Hull (cells v j) x) :
    Hull (fun p => cells v i p ∧ cells v j p) x :=
  common_hull (h.separates i j) (fun _ c d => ⟨c,d⟩) a b

theorem nonflat (i j : Row) (ne : i ≠ j) : Across (cells v i) (cells v j) := by
  obtain ⟨x,a,b⟩ := beyond i j ne
  obtain ⟨l,p⟩ := h.planes (label i)
  refine ⟨l,?_,v x,⟨x,a,rfl⟩,((p x).2 (fun k => b ((incidence _ _).mp k))).ne'⟩
  rintro _ ⟨y,m,rfl⟩
  exact (p y).1 ((incidence _ _).mpr m)

end Certified
end VertexDecision.Cap.Patch
