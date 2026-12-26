import VertexDecision.UniversalRegularShift
import VertexDecision.UniversalFabricBase

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

open Trace
open VertexDecision.Universal.Lattice (read unit)
variable {p q : Pt} {u : ℤ} {δ : ℝ} {b : Mask}

def offset (p : Pt) := -pin - Trace.center p

def axis (i : Fin 4) := spin i (0,-1)

def contact (i : Fin 4) := move (spin i pin)

theorem direction (h : step p q) : ∃ i, realPt (q-p) = axis i := by
  have a := Trunk.near_iff.mpr h
  simp only [Trunk.neighbors,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl
  · exact ⟨0,by ext <;> simp [axis,spin,realPt]⟩
  · exact ⟨1,by ext <;> simp [axis,spin,turn,realPt]⟩
  · exact ⟨2,by ext <;> simp [axis,spin,turn,realPt]⟩
  exact ⟨3,by ext <;> simp [axis,spin,turn,realPt]⟩

theorem contact_eq (hu : 0 < u) {i : Fin 4} (h : realPt (q-p) = axis i) :
    atCorner (offset p) (unit u)⁻¹ (Trunk.post u p q) = contact i := by
  change offset p + Lattice.read u _ = _
  rw [(Trunk.post_ok u p q).read_eq hu,h]
  fin_cases i <;> ext <;> simp [offset,axis,move,pin,spin,turn,contact] <;> ring

theorem pin_at (hu : 0 < u) (h : step p q) :
    atCorner (offset p) (unit u)⁻¹ (Trunk.post u p q) ∈ outline δ b := by
  obtain ⟨i,g⟩ := direction h
  rw [contact_eq hu g]
  exact move_point (point _ _ _)

theorem kept (hu : 0 < u) {x : XY} (hx : x ∈ Trunk.core u p) :
    atCorner (offset p) (unit u)⁻¹ x ∈ convexHull ℝ (outline δ b) := by
  have a : Lattice.LR u (Lattice.fortieths u 8) (1/5) := by
    convert Lattice.fortieths_ok u 8 using 1
    norm_num
  have v := (Lattice.LR.zero u).xy a
  have w := a.xy (Lattice.LR.zero u)
  have g := Trunk.middle_ok u p
  have r {y : V2} {t : XY} (ok : Lattice.At u t y)
      (s : |(y-Trace.center p).1| ≤ 1/5) (k : |(y-Trace.center p).2| ≤ 1/5) :
      atCorner (offset p) (unit u)⁻¹ t ∈ convexHull ℝ (outline δ b) := by
    change offset p + Lattice.read u t ∈ _
    rw [ok.read_eq hu,show offset p + y = move (y-Trace.center p) by unfold offset move; abel]
    exact move_core (diamond s k)
  simp only [Trunk.core,Trunk.frame,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · apply r ((g.sub w).sub v) <;> norm_num
  · apply r ((g.add w).sub v) <;> norm_num
  · apply r ((g.add w).add v) <;> norm_num
  apply r ((g.sub w).add v) <;> norm_num

theorem core (hu : 0 < u) {use : Pt → Prop} {x : XY} (hx : x ∈ Trunk.tile u p use) :
    atCorner (offset p) (unit u)⁻¹ x ∈ convexHull ℝ (outline δ b) := by
  have t (k : x ∈ Trunk.tips u p use) : atCorner (offset p) (unit u)⁻¹ x ∈ outline δ b := by
    obtain ⟨q,e,rfl⟩ := List.mem_map.mp k
    exact pin_at hu (Trunk.near_iff.mp (List.mem_filter.mp e).1)
  unfold Trunk.tile at hx
  dsimp only at hx
  split at hx
  · exact subset_convexHull ℝ _ (t hx)
  exact (List.mem_append.mp hx).elim (fun v => subset_convexHull ℝ _ (t v)) (kept hu)

end VertexDecision.Universal.Regular
