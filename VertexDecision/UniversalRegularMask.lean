import VertexDecision.UniversalRegularRoof

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000


abbrev Mask := Fin 4 → Mode

def spin : Fin 4 → V2 → V2
  | 0 => id
  | 1 => turn
  | 2 => turn ∘ turn
  | _ => turn ∘ turn ∘ turn

def stock (δ : ℝ) (b : Mask) := tile δ (b 0) (b 1) (b 2) (b 3)
def area (δ : ℝ) (b : Mask) := Lock.Plate.corners (stock δ b)

def through (δ : ℝ) (b : Mask) (i : Fin 4) :=
  region δ (b i) (b (i+1)) (b (i+2)) (b (i+3))

variable {δ L : ℝ} {b : Mask} {j : Bool} {z : V2}

theorem iso (i : Fin 4) (x y : V2) : sq2 (spin i x - spin i y) = sq2 (x-y) := by
  fin_cases i <;> simp [spin,turn,sq2,dot2] <;> ring

theorem at_side (i : Fin 4) : area δ b = spin i '' through δ b i := by
  ext z
  fin_cases i
  · change z ∈ area δ b ↔ z ∈ id '' area δ b
    rw [Set.image_id]
  · constructor
    · exact fun h => unturn h
    rintro ⟨p,h,rfl⟩
    exact rotate h
  · constructor
    · intro h
      have k : z ∈ region δ (b 0) (b 1) (b 2) (b 3) := h
      obtain ⟨p,r,rfl⟩ := unturn k
      obtain ⟨q,t,rfl⟩ := unturn r
      exact ⟨q,t,rfl⟩
    rintro ⟨p,h,rfl⟩
    exact rotate (rotate h)
  constructor
  · intro h
    have k : z ∈ region δ (b 0) (b 1) (b 2) (b 3) := h
    obtain ⟨p,r,rfl⟩ := unturn k
    obtain ⟨q,t,rfl⟩ := unturn r
    obtain ⟨w,u,rfl⟩ := unturn t
    exact ⟨w,u,rfl⟩
  rintro ⟨p,h,rfl⟩
  exact rotate (rotate (rotate h))

theorem point (δ : ℝ) (b : Mask) (i : Fin 4) : spin i pin ∈ area δ b := by
  rw [at_side i]
  exact ⟨pin,marked _ _ _ _ _,rfl⟩

def seats (L : ℝ) (i : Fin 4) (j : Bool) :=
  spin i ∘ mouth (1/(10*L)) j

theorem support (big : 40000 ≤ L) {i : Fin 4} (h : b i = some j) :
    Ten.Opening.Roof L (seats L i j ⁻¹' area (1/(10*L)) b) := by
  have p : 0 < L := by linarith
  have k : seats L i j ⁻¹' area (1/(10*L)) b =
      localFace L j (b (i+1)) (b (i+2)) (b (i+3)) := by
    rw [at_side i,through,h]
    ext z
    change (spin i (mouth _ j z) ∈ spin i '' _) ↔ _
    constructor
    · rintro ⟨w,k,g⟩
      exact ⟨w,k,(congrArg (inverse L j) (StrictTree.move_injective (iso i) g)).trans (inverse_left p _ _)⟩
    rintro ⟨w,q,rfl⟩
    rw [inverse_right p]
    exact ⟨w,q,rfl⟩
  rw [k]
  exact roof big

theorem fit (big : 40000 ≤ L) {i : Fin 4} (h : b i = some j) :
    Fabric.Slim (seats L i j ⁻¹' convexHull ℝ (area (1/(10*L)) b)) L := by
  rw [at_side i,StrictTree.move_hull (iso i),through,h,seats,Set.preimage_comp,
    Set.preimage_image_eq _ (StrictTree.move_injective (iso i))]
  exact accepts big

end VertexDecision.Universal.Regular
