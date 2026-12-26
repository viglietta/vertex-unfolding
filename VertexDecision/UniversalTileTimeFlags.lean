import VertexDecision.UniversalTileTimePoints

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open Printer
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {h : ∀ i, 0 < u i} {n m : A → ℕ} {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
  {z : ∀ i, Distance.Block (Q i)} {e : ∀ i, Rail (u i) (h i) (Q i)}

theorem existsT {X : A → Type} {l : (x : A) → Listing (X x)} {c : ∀ x, X x → Word}
    (p : Given w l c) (f : ∀ x, X x → Prop)
    (b : ∀ {B : Type} {v : B → Word} (j : B → A) (k : ∀ i, X (j i)),
      Fast v (fun i => w (j i)) → Fast v (fun i => c (j i) (k i)) →
        Bit v (fun i => decide (f (j i) (k i)))) :
    Bit w fun i => decide (∃ k, f i k) := by
  refine (Rows.any p (d:=fun i k => decide (f i k)) b).change fun i => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,(l i).all]

theorem presentT (d : Ready w h Q) (a : Fast w fun i => blockName (z i)) :
    Small w fun i => present (h i) (z i) := by
  apply Small.over
  intro k
  apply Small.bit
  apply existsT (Given.pair d.rods booleans) (fun i y => Arrives (z i) k y.1 y.2)
  intro B v j g t b
  exact arrivesT (via d j t) (a.via j t) (left b)
    (Small.bit (f:=fun i => (g i).2) (right b)) (Small.const k)

def thin (p : Flags) := decide (∃ x y, ∀ i, p i = true → i = x ∨ i = y)

theorem thin_eq {n m : ℕ} {u : ℤ} {Q : Fin m → Equation (Fin n)} (h : 0 < u) (z : Distance.Block Q) :
    thin (present h z) = decide (simple h z) := by
  apply Bool.eq_iff_iff.mpr
  rw [thin,decide_eq_true_eq,decide_eq_true_eq]
  simp [present,simple]

theorem simpleT (d : Ready w h Q) (a : Fast w fun i => blockName (z i)) :
    Bit w fun i => decide (simple (h i) (z i)) :=
  ((presentT d a).post fun p => [thin p]).change fun i => by rw [thin_eq]

theorem poseT (d : Ready w h Q) (a : Fast w fun i => blockName (z i))
    (b : ∀ i, ¬ simple (h i) (z i)) : Small w fun i => Bough.pose (h i) (z i) :=
  ((presentT d a).map fun p => Regular.pose (stem p) false).change fun i => (pose (b i)).symm

theorem gapT (d : Ready w h Q) (a : Fast w fun i => blockName (z i))
    (b : ∀ i, ¬ simple (h i) (z i)) : Point w fun i => Bough.vacant (h i) (z i) := by
  refine ((centerT a).add (Point.table ((presentT d a).map fun p => unitVec (missing p)))).change fun i => ?_
  rw [← (vector _ _).mpr (vacancy (b i)),add_sub_cancel]

end VertexDecision.Universal.TileTime
