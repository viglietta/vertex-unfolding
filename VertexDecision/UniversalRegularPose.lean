import VertexDecision.UniversalRegularGrid
import VertexDecision.UniversalFabricSeat

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

open Trace
open VertexDecision.Universal.Lattice (read unit)
variable {p q : Pt} {u : ℤ} {δ : ℝ} {b : Mask}

open Ten.World Tilt
open VertexMachine.UniversalRun (receiver)

def pose (i : Fin 4) (j : Bool) : Pose where
  org := 0
  u := Fabric.hand j (spin i (1,0))
  v := -axis i
  axes := by
    fin_cases i <;> cases j <;> constructor <;>
      norm_num [Fabric.hand,spin,axis,turn,sq2,dot2]

theorem equiv (L : ℝ) (i : Fin 4) (j : Bool) (z : V2) :
    embed (pose i j) (contact i) (Fabric.factor L) z = move (seats L i j z) := by
  fin_cases i <;> cases j <;> ext <;>
    simp [pose,Fabric.hand,spin,axis,turn,embed,contact,move,Lock.place,seats,mouth,
      Narrow.signX,pin,Fabric.factor] <;> ring

theorem full {L : ℚ} (big : (40000:ℚ) ≤ L) {i : Fin 4} {j : Bool} (h : b i = some j) :
    ∀ z ∈ Stock.shown L 0 (.inl true),
    embed (pose i j) (contact i) (Fabric.factor L) z ∈
      convexHull ℝ (outline (1/(10*L)) b) := by
  have k := fit (by exact_mod_cast big : (40000:ℝ) ≤ L) h
  rintro _ ⟨v,hv,rfl⟩
  rw [equiv]
  apply move_core
  change v ∈ receiver L at hv
  simp only [receiver,List.mem_cons,List.not_mem_nil,or_false] at hv
  change real2 v ∈ seats L i j ⁻¹' convexHull ℝ (area (1/(10*(L:ℝ))) b)
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · simpa [real2] using k.left
  · simpa [real2] using k.knee
  · simpa [real2,show ((0,0):V2) = 0 from rfl] using k.zero
  · simpa [real2] using k.right
  simpa [real2] using k.high

theorem clear {L : ℝ} (big : 40000 ≤ L) {i : Fin 4} {j : Bool} (h : b i = some j) :
    Ten.Opening.Roof L ((embed (pose i j) (contact i) (Fabric.factor L)) ⁻¹'
      outline (1/(10*L)) b) := by
  have eq : (embed (pose i j) (contact i) (Fabric.factor L)) ⁻¹' outline (1/(10*L)) b =
      seats L i j ⁻¹' area (1/(10*L)) b := by
    rw [contour]
    ext z
    rw [Set.mem_preimage,equiv,Set.mem_preimage]
    constructor
    · rintro ⟨v,hv,e⟩
      exact (StrictTree.move_injective move_rigid e) ▸ hv
    exact fun hz => Set.mem_image_of_mem _ hz
  rw [eq]
  exact support big h

end VertexDecision.Universal.Regular
