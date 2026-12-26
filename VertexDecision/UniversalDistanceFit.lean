import VertexDecision.UniversalDistanceGlue

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open VertexDecision.Universal.Wire (Sheet route)
variable {h : 0 < u} {M : Sheet u h Q → Motion} {D : Design Q s}

def margin : Sheet u h Q → ℝ
  | .inl (.inl _) => 5
  | .inl (.inr _) => 18
  | .inr _ => 8

def Close (M : Sheet u h Q → Motion) (k : Sheet u h Q) (S : Set V2) :=
  ∀ x ∈ S, ∃ y ∈ convexHull ℝ (sheetArea M k), dist x y ≤ margin k

theorem Close.controls (M : Sheet u h Q → Motion) (k : Sheet u h Q) :
    Close M k (sheetArea M k) := by
  intro x hx
  refine ⟨x,subset_convexHull ℝ _ hx,?_⟩
  rcases k with (_|_)|_ <;> norm_num [margin]

theorem enlarge {S T : Set V2} {c : V2} {r t w : ℝ} (b : Box c r S)
    (a : ∀ x ∈ T, ∃ y ∈ convexHull ℝ S, dist x y ≤ t) (k : t+r ≤ w) : Box c w T := by
  intro x hx
  obtain ⟨y,hy,e⟩ := a x hx
  exact (dist_triangle _ _ _).trans ((add_le_add e (b.hull _ hy)).trans k)

structure Routed (D : Design Q s) (M : Sheet u h Q → Motion) : Prop where
  large : 10^9 ≤ u
  small : Bounded D (1/100)
  frame : Transport D M
  attached : Registered D h (M ∘ Sum.inr)
  stations : Local h (M ∘ Sum.inr)

theorem Routed.fits (r : Routed D M) {k : Sheet u h Q} {S : Set V2} (close : Close M k S) :
    (sheetBand k).fits S := by
  rcases k with (i|e)|k
  · exact enlarge (r.frame.tile r.small i) close (by norm_num [margin])
  · exact enlarge (r.frame.cable r.small e) close (by norm_num [margin])
  exact enlarge (r.attached.stock r.large r.small r.stations k) close (by norm_num [margin])

theorem Routed.stock_fits (r : Routed D M) (k : Sheet u h Q) :
    (sheetBand k).fits (sheetArea M k) :=
  r.fits (Close.controls M k)

theorem Routed.near (r : Routed D M) {i j : Sheet u h Q}
    (touch : ¬ Disjoint (convexHull ℝ (sheetArea M i)) (convexHull ℝ (sheetArea M j))) :
    ∃ g, (sheetBand i).atGroup g ∧ (sheetBand j).atGroup g :=
  collision (r.stock_fits i) (r.stock_fits j) touch

open StrictTree ContactOptions UniversalWrite

theorem Routed.clearance {F W : Type} (r : Routed D M) (ref : F → Sheet u h Q)
    (uses : F → W → Prop) (pose : F → W → V2) (turns : F → Stage) (T : StrictTree.Tree F)
    (fit : ∀ i, Close M (ref i) (StrictTree.corners uses pose i))
    (verify : ∀ g i j, (sheetBand (ref i)).atGroup g → (sheetBand (ref j)).atGroup g →
      i ≠ j → ¬ T.adj i j →
      Disjoint (shape uses pose i) (shape uses pose j) ∨ RetreatPair uses pose turns i j) :
    ∀ i j, i ≠ j → ¬ T.adj i j →
      Disjoint (shape uses pose i) (shape uses pose j) ∨ RetreatPair uses pose turns i j := by
  intro i j ne adj
  by_cases b : Disjoint (shape uses pose i) (shape uses pose j)
  · exact .inl b
  obtain ⟨g,f,k⟩ := collision (r.fits (fit i)) (r.fits (fit j)) b
  exact verify g i j f k ne adj

theorem Routed.stages {F W : Type} (r : Routed D M) (ref : F → Sheet u h Q)
    (uses : F → W → Prop) (pose : F → W → V2) (turns : F → Stage) (T : StrictTree.Tree F)
    {pos : W → V3} {pins : F → W} {d : Variants.Frame F W}
    (metric : StrictTree.Metric pos uses pose) (sign : Variants.Up d pose)
    (extreme : Extreme uses pose)
    (links : ∀ i, i ≠ T.root → Link uses pose i (T.parent i) (pins i))
    (keep : ∀ i, i ≠ T.root → Stage.Joint (turns i) (turns (T.parent i)) (pose i (pins i)))
    (edges : ∀ i, i ≠ T.root → shape uses pose i ∩ shape uses pose (T.parent i) = {pose i (pins i)})
    (fit : ∀ i, Close M (ref i) (StrictTree.corners uses pose i))
    (verify : ∀ g i j, (sheetBand (ref i)).atGroup g → (sheetBand (ref j)).atGroup g →
      i ≠ j → ¬ T.adj i j →
      Disjoint (shape uses pose i) (shape uses pose j) ∨ RetreatPair uses pose turns i j) :
    Ready pos uses d T pins turns pose :=
  ⟨metric,sign,extreme,links,keep,edges,r.clearance ref uses pose turns T fit verify⟩

end VertexDecision.Universal.Distance
