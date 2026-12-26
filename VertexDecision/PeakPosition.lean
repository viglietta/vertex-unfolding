import VertexDecision.WallSeam
import VertexDecision.WallSize
import VertexDecision.LateCourt

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3) (δ : ℝ → ℝ)
variable (h r d : ℝ) (u : Side A.Tile → V2) (N : Bool × A.WallIndex → V2)

def upperLine := D.H + h*(1+r)

def edgeZ (b : Bool) (p : A.WallIndex) (i : Bool) :=
  D.H - (slotPoint b i (D.rate (host A.plates.special b p)) h r).2

def markZ (b : Bool) (p : A.WallIndex) : Fin 3 → ℝ
  | 0 => D.edgeZ h r b p false
  | 1 => D.upperLine h r
  | 2 => D.edgeZ h r b p true

def ceiling : High A.Tile A.WallIndex → ℝ
  | (_,.inl (.inl _)) => D.upperLine h r
  | (i,.inl (.inr p)) => D.markZ h r false p i
  | (i,.inr p) => D.markZ h r true p i

def peakPos : Apex A := fun i =>
  realize (δ d) (Sum.elim (fun _ => D.H) (D.ceiling h r) i)
    (placeAt (D.low X pos d) u (D.lifted X pos h r d) N i)

omit [Fintype R] in
theorem peak_post (b : Bool) (p : A.WallIndex) (i : Bool) :
    D.peakPos X pos δ h r d u N (Cap.S b p (if i then 2 else 0)) =
      D.post X pos δ h r d (host A.plates.special b p) b i := by
  cases b <;> cases i <;> rfl

theorem peak_attached : D.Attached X pos δ h r d (D.peakPos X pos δ h r d u N) :=
  ⟨fun _ => rfl,D.peak_post X pos δ h r d u N⟩

omit [Fintype R] in
theorem peak_slot (b : Bool) (p : A.WallIndex) :
    D.peakPos X pos δ h r d u N (Cap.S b p 1) = realize (δ d) (D.upperLine h r) (N (b,p)) := by
  cases b <;> rfl

omit [Fintype R] in
theorem peak_hub (s : Side A.Tile) :
    D.peakPos X pos δ h r d u N (Cap.H s) = realize (δ d) (D.upperLine h r) (u s) := rfl

omit [Fintype R] in
theorem peak_flat :
    flatPlan (D.peakPos X pos δ h r d u N) =
      squeeze (δ d) ∘ placeAt (D.low X pos d) u (D.lifted X pos h r d) N := rfl

variable {D X pos δ h r d u N}

omit [Fintype R] in
theorem edge_range (s : ∀ j, Small (D.rate j) h r) (b : Bool) (p : A.WallIndex) (i : Bool) :
    D.H < D.edgeZ h r b p i ∧ D.edgeZ h r b p i ≤ D.upperLine h r := by
  let j := host A.plates.special b p
  let t := tick b i (D.rate j) h
  have k : 0 < t ∧ t < 1 := (s j).inner b i
  have m := s j
  have t1 : r*t*(1-t) ≤ r :=
    (mul_le_of_le_one_right (mul_nonneg m.weak k.1.le) (sub_le_self 1 k.1.le)).trans
      (mul_le_of_le_one_right m.weak k.2.le)
  refine ⟨?_,?_⟩
  · have y : (slotPoint b i (D.rate j) h r).2 < 0 := WallLine.above m.rise m.weak k.1 k.2
    change D.H < D.H - (slotPoint b i (D.rate j) h r).2
    linarith
  change D.H - -h*(1+r*t*(1-t)) ≤ D.H + h*(1+r)
  linarith only [mul_le_mul_of_nonneg_left t1 m.rise.le]

omit [Fintype R] in
theorem line_lt (s : ∀ j, Small (D.rate j) h r) : D.H < D.upperLine h r :=
  lt_add_of_pos_right _ (mul_pos (s none).rise (by linarith [(s none).weak]))

omit [Fintype R] in
theorem high_range (s : ∀ j, Small (D.rate j) h r) (i : High A.Tile A.WallIndex) :
    D.H < D.ceiling h r i ∧ D.ceiling h r i ≤ D.upperLine h r := by
  have a : D.H < D.upperLine h r ∧ D.upperLine h r ≤ D.upperLine h r := ⟨line_lt s,le_rfl⟩
  have b (q p i) : D.H < D.markZ h r q p i ∧ D.markZ h r q p i ≤ D.upperLine h r := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact edge_range s q p false
    · exact a
    · exact edge_range s q p true
  rcases i with ⟨k,(t|p)|p⟩
  · exact a
  · exact b false p k
  · exact b true p k

theorem peak_overlay (rise : D.rises X pos d) (s : ∀ j, Small (D.rate j) h r) (dp : 0 < δ d)
    (g : A.plan.Court A.plates.special (D.low X pos d) u (D.lifted X pos h r d))
    (fan : ∀ b p, Cell.Fan (N (b,p)) (D.lifted X pos h r d b p false) (D.lifted X pos h r d b p true)
      (A.plan.wallHub A.plates.special u b p)) :
    A.plan.Overlay A.plates.special (D.low X pos d) u (D.lifted X pos h r d) N (δ d)
      (D.peakPos X pos δ h r d u N) :=
  ⟨dp,g,rise.streets _ s g.ring.toHubs fan,rise.slotted _ s g.ring.toHubs fan,rfl⟩

variable {j : A.Tile} {sel : Nonroot j → Fin 3} {C : Cladding A.WallIndex sel}

omit [Fintype R] in
theorem peak_levels (s : ∀ i, Small (D.rate i) h r) (tiny : h < 1/2)
    (above : ∀ i, D.upperLine h r < (C.frame i).D.2.2)
    (below : ∀ i, (C.frame i).D.2.2 < D.H + 1) :
    Levels (D.peakPos X pos δ h r d u N) C D.H (D.upperLine h r) := by
  refine ⟨fun _ => rfl,fun i => (high_range s i).1,?_,above,below,?_⟩
  · rintro (i|i)
    · exact (line_lt s).le
    exact (high_range s i).2
  unfold upperLine
  linarith only [tiny,mul_le_mul_of_nonneg_left (s none).mild (s none).rise.le]

end VertexDecision.Cap.Pins.Parameters
