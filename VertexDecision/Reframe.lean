import VertexDecision.Filled
import VertexDecision.Cutouts

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate

variable {d : Descriptor} {w : Pole} {s t : ℝ} {u v x : V2} {A B : Set V2}

theorem quarter_dist (w : Pole) (x y : V2) :
    sq2 (quarter w x-quarter w y) = sq2 (x-y) := by
  cases w <;> simp [quarter,turn,dot2,sq2] <;> ring

theorem spin (s : ℝ) (a b c d : Label) :
    turn '' Lock.Plate.corners (ordinary s b c d a) = Lock.Plate.corners (ordinary s a b c d) := by
  have map (l : List V2) : turn '' Lock.Plate.corners l = Lock.Plate.corners (l.map turn) := by
    ext z
    simp [Lock.Plate.corners]
  rw [map]
  have eq : (turn ∘ (turn ∘ turn ∘ turn)) = id := funext fourth
  ext z
  simp only [ordinary,List.map_append,List.map_map,eq,List.map_id,Lock.Plate.corners,
    Set.mem_ofPred_eq,List.mem_append]
  tauto

theorem cycle (a b c d : Label) : Allowed a b c d → Allowed b c d a := by
  simp only [Allowed,total]
  omega

def Side (d : Descriptor) (s : ℝ) (w : Pole) : Set V2 :=
  quarter w ⁻¹' d.cornerSet s

theorem quarter_inv (w : Pole) : Function.Bijective (quarter w) := by
  have t : Function.Bijective turn :=
    Function.bijective_iff_has_inverse.mpr ⟨turn ∘ turn ∘ turn,fourth,fourth⟩
  cases w
  · exact t.comp t
  · exact Function.bijective_id
  · exact t.comp (t.comp t)
  · exact t

theorem quarter_side (d : Descriptor) (s : ℝ) (w : Pole) :
    quarter w '' Side d s w = d.cornerSet s :=
  Set.image_preimage_eq _ (quarter_inv w).surjective

theorem reframe (ok : d.admissible) (bond : d.bonded w = true) (s : ℝ) :
    ∃ a : Pattern (d.owns w), a.admissible ∧ face s a = Side d s w := by
  suffices h : ∃ a : Pattern (d.owns w), a.admissible ∧ quarter w '' face s a = d.cornerSet s by
    obtain ⟨a,b,e⟩ := h
    exact ⟨a,b,Set.image_injective.mpr (quarter_inv w).1 (e.trans (quarter_side d s w).symm)⟩
  have tiles (a b c f : Label) (h : a.bond = true) (t : Allowed a b c f)
      (g : quarter w '' Lock.Plate.corners (ordinary s a b c f) = d.cornerSet s)
      (p : d.owns w = a.owns) :
      ∃ r : Pattern (d.owns w), r.admissible ∧ quarter w '' face s r = d.cornerSet s := by
    rw [p]
    have l : attached a.owns = a := by cases a <;> first | rfl | contradiction
    refine ⟨.tile b c f (by rw [l]; exact t),trivial,?_⟩
    simpa only [face,vertices,l] using g
  cases d with
  | tile a b c d =>
    cases w with
    | bottom =>
      exact tiles a b c d bond ok (Set.image_id _) rfl
    | right =>
      exact tiles b c d a bond (cycle _ _ _ _ ok) (spin _ _ _ _ _) rfl
    | top =>
      apply tiles c d a b bond (cycle _ _ _ _ (cycle _ _ _ _ ok)) _ rfl
      rw [quarter,Set.image_comp,spin,spin]
      rfl
    | left =>
      apply tiles d a b c bond (cycle _ _ _ _ (cycle _ _ _ _ (cycle _ _ _ _ ok))) _ rfl
      rw [quarter,Set.image_comp,Set.image_comp,spin,spin,spin]
      rfl
  | station o f =>
    cases w <;> try contradiction
    have eq : (Descriptor.station o f).owns .bottom = o := by cases o <;> rfl
    rw [eq]
    exact ⟨.special f,ok,Set.image_id _⟩
  | _ => cases w <;> contradiction

theorem scale_bond (bond : d.bonded w = true) (s : ℝ) : d.factor s = (2/5:ℝ)^2 := by
  cases d <;> first | rfl | cases w <;> contradiction

def zoom (t : ℝ) (z : V2) := t • z

theorem zoom_dist (t : ℝ) (x y : V2) : sq2 (zoom t x - zoom t y) = t^2 * sq2 (x-y) := by
  simp [zoom,dot2,sq2]; ring

theorem zoom_apart (ht : 0 < t) (h : Apart A B) : Apart (zoom t '' A) (zoom t '' B) := by
  have eq (n z : V2) : dot2 n (zoom t z) = t * dot2 n z := by simp [dot2,zoom]; ring
  rcases h with ⟨n,c,e,i⟩|⟨n,c,e,i⟩|⟨n,c,e,i,j⟩
  · refine .inl ⟨n,t*c,e,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [eq,i z hz]
  · refine .inr (.inl ⟨n,t*c,e,?_⟩)
    rintro _ ⟨z,hz,rfl⟩
    rw [eq,i z hz]
  · refine .inr (.inr ⟨n,t*c,e,?_,?_⟩)
    · rintro _ ⟨z,hz,rfl⟩
      rw [eq]
      exact mul_le_mul_of_nonneg_left (i z hz) ht.le
    · rintro _ ⟨z,hz,rfl⟩
      rw [eq]
      exact mul_le_mul_of_nonneg_left (j z hz) ht.le

end VertexDecision.Trace.Build
