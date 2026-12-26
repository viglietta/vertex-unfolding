import VertexDecision.UniversalCompactBase
import VertexDecision.UniversalCompactRoof

noncomputable section
namespace VertexDecision.Universal.Compact
open Flare Regular
open Trace (Pt)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {d : ℝ} {M : Regular.Mask} {i : Fin 4}

private theorem original {z : V2} (p : z ∈ shape d) :
    z = apex d ∨ z ∈ region d (some false) (some false) none (some true) := by
  simp only [shape,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|p
  · exact .inl rfl
  right
  change z ∈ [Narrow.side d false 0,Narrow.side d false 1,Narrow.side d false 2,
    Narrow.side d false 3,turn (Narrow.side d false 0),turn (Narrow.side d false 1),
    turn (Narrow.side d false 2),turn (Narrow.side d false 3),spin 2 pin,
    spin 3 (Narrow.side d true 0),spin 3 (Narrow.side d true 1),
    spin 3 (Narrow.side d true 2),spin 3 (Narrow.side d true 3)]
  have mid : Narrow.side d true 1 = pin := by
    simp [Narrow.side,Narrow.profile,pin,Fin.reduceSub]
  have mid' : Narrow.side d false 2 = pin := rfl
  rw [mid,mid']
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem subset (h : Good M i) : Lock.Plate.corners (cut d i) ⊆
    insert (move (spin i (apex d))) (Regular.outline d M) := by
  intro z p
  change z ∈ cut d i at p
  obtain ⟨w,u,rfl⟩ := List.mem_map.mp p
  obtain ⟨x,v,rfl⟩ := List.mem_map.mp u
  rcases original v with rfl|a
  · exact .inl rfl
  right
  apply move_point
  rw [at_side i,through,h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact Set.mem_image_of_mem _ a

theorem pin_at (d : ℝ) (M : Regular.Mask) (k : Fin 4) :
    Regular.contact k ∈ Lock.Plate.corners (rim d M) := by
  unfold rim
  cases choice M with
  | none => exact move_point (Regular.point d M k)
  | some i =>
    have keep (j : Fin 4) : spin j pin ∈ shape d := by
      fin_cases j <;> simp [shape,spin]
    have add (a b : Fin 4) : spin a (spin b pin) = spin (a+b) pin := by
      fin_cases a <;> fin_cases b <;> simp [spin,turn,pin,Fin.reduceAdd]
    have eq : spin i (spin (k-i) pin) = spin k pin := by rw [add,add_sub_cancel]
    change move (spin k pin) ∈ cut d i
    rw [← eq]
    exact List.mem_map_of_mem (List.mem_map_of_mem (keep _))

theorem inside (s : Regular.Small d) (i : Fin 4) :
    dist (spin i (apex d)) 0 < 7/8 := by
  have p := s.pos
  have pos : 0 < rise d := by unfold rise; positivity
  have hi : rise d < 7/8 := by
    unfold rise
    rw [div_lt_iff₀ (by positivity)]
    linarith
  fin_cases i <;> simp [spin,turn,apex,max_lt_iff,abs_lt] <;>
    repeat' first | apply And.intro | linarith only [pos,hi]

theorem clear {L : ℝ} (big : 40000 ≤ L) {M : Regular.Mask} {k : Fin 4} {j : Bool}
    (h : M k = some j) :
    Ten.Opening.Roof L ((embed (pose k j) (Regular.contact k) (Fabric.factor L)) ⁻¹'
      Lock.Plate.corners (rim (1/(10*L)) M)) := by
  have atPin : 0 ∈ (embed (pose k j) (Regular.contact k) (Fabric.factor L)) ⁻¹'
      Lock.Plate.corners (rim (1/(10*L)) M) := by
    simpa [Set.mem_preimage,embed,Lock.place] using pin_at (1/(10*L)) M k
  unfold rim at atPin ⊢
  cases e : choice M with
  | none => exact Regular.clear big h
  | some i =>
    rw [e] at atPin
    have g := chosen e
    have ok := outer big g h
    exact ⟨atPin,fun z hz => ok.inner z (subset g hz),fun z hz => ok.outer z (subset g hz)⟩

theorem normal {r : ℝ} (big : 40000 ≤ r) (p : Pt) (M : Regular.Mask) :
    Distance.Box (Trace.center p) (7/8)
      ((fun z => z-Regular.offset p) '' Lock.Plate.corners (rim (1/(10*r)) M)) := by
  unfold rim
  cases e : choice M with
  | none => exact Awning.normal big p M
  | some i =>
    rintro _ ⟨z,k,rfl⟩
    rcases subset (d:=1/(10*r)) (chosen e) k with rfl|m
    · change dist (move (spin i (apex (1/(10*r)))) - Regular.offset p) _ ≤ _
      rw [show ∀ y, move y - Regular.offset p = y + Trace.center p by
        intro y; unfold move Regular.offset; abel,dist_add_self_left]
      simpa [dist_zero_right] using (inside (Regular.small big) i).le
    exact Awning.normal big p M _ ⟨_,m,rfl⟩

end VertexDecision.Universal.Compact
