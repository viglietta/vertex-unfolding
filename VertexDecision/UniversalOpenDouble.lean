import VertexDecision.UniversalOpenReceiver

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology
open Narrow (signX)

variable {r L : ℝ} {m i k : ℕ} {j : Bool} {a : ℕ → Turn} {f : ℝ → ℕ → Turn}

variable {T S : Set V2} {δ : ℝ} {t s : Turn}

def reflect (L : ℝ) (z : V2) : V2 := (z.1,-5/2*L-z.2)

theorem reflect_rigid (L : ℝ) (x y : V2) : sq2 (reflect L x - reflect L y) = sq2 (x-y) := by
  simp [reflect,sq2,dot2]
  ring

theorem reflect_center (L : ℝ) : reflect L '' center L = center L := by
  have h : ∀ x ∈ center L, reflect L x ∈ center L := by
    rintro _ ⟨i,rfl⟩
    refine ⟨9-i,?_⟩
    fin_cases i <;> ext <;> norm_num [plate,reflect,Fin.reduceFinMk,Fin.reduceSub] <;> ring
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun x p => h _ p) ?_
  intro x hx
  refine ⟨_,h x hx,?_⟩
  ext <;> simp [reflect]

def side (L : ℝ) (d : Bool) : V2 → V2 := if d then reflect L else id

theorem side_rigid (L : ℝ) (d : Bool) (x y : V2) : sq2 (side L d x - side L d y) = sq2 (x-y) := by
  cases d
  · rfl
  exact reflect_rigid L x y

theorem side_center (L : ℝ) (d : Bool) : side L d '' center L = center L := by
  cases d
  · simp [side]
  exact reflect_center L

def layout (m : ℕ) (L : ℝ) (a : ℕ → Turn) (d j : Bool) (i : ℕ) :=
  side L d ∘ move m L j a i

def copy (m : ℕ) (L : ℝ) (a : ℕ → Turn) (d j : Bool) (i : ℕ) :=
  side L d '' points m L j a i

def panel (m : ℕ) (L : ℝ) (a : ℕ → Turn) (d j : Bool) (i : ℕ) :=
  convexHull ℝ (copy m L a d j i)

def hub (L : ℝ) := convexHull ℝ (center L)
def dock (L : ℝ) (d : Bool) (t : Turn) (T : Set V2) := convexHull ℝ (side L d '' t.act '' T)

theorem layout_rigid (m : ℕ) (L : ℝ) (a : ℕ → Turn) (d j : Bool) (i : ℕ) (x y : V2) :
    sq2 (layout m L a d j i x - layout m L a d j i y) = sq2 (x-y) := by
  simp only [layout,Function.comp_apply,side_rigid,move_rigid]

theorem panel_eq (m : ℕ) (L : ℝ) (a : ℕ → Turn) (d j : Bool) (i : ℕ) :
    panel m L a d j i = convexHull ℝ (layout m L a d j i '' raw m L j i) := by
  simp only [panel,copy,points,layout,Function.comp_def,Set.image_image]

theorem panel_hub (m : ℕ) (L : ℝ) (a : ℕ → Turn) (d j : Bool) :
    panel m L a d j (m+3) = hub L := by
  rw [panel,copy,center_eq,side_center]
  rfl

theorem layout_pin (d : Bool) (e : i ≤ m+2) :
    layout m L a d j i (anchor (World.key L j) m i) = layout m L a d j (i+1) 0 := by
  simp only [layout,Function.comp_apply,middle_pin e]

theorem Decorated.local_pin (h : Decorated m L a) (d j : Bool) (e : i ≤ m+2) :
    panel m L a d j i ∩ panel m L a d j (i+1) = {layout m L a d j (i+1) 0} :=
  StrictTree.move_inter (side_rigid L d) (h.hinge j e)

theorem Decorated.local_gap (h : Decorated m L a) (d j : Bool) (b : i+2 ≤ k) (e : k ≤ m+3) :
    Disjoint (panel m L a d j i) (panel m L a d j k) := by
  rw [panel,panel,copy,copy,StrictTree.move_hull (side_rigid L d),StrictTree.move_hull (side_rigid L d)]
  exact Set.disjoint_image_of_injective (StrictTree.move_injective (side_rigid L d)) (h.apart j b e)

theorem Allowed.pin (u : Allowed m L a δ) (d : Bool) (h : Roof L T) (near : Retreat.near δ t) :
    hub L ∩ dock L d t T = {side L d 0} := by
  have v := StrictTree.move_inter (side_rigid L d) (u.base_pin h near)
  rw [side_center] at v
  exact v

theorem Allowed.below (u : Allowed m L a δ) (d : Bool) (h : Roof L T) (near : Retreat.near δ t)
    (j : Bool) (hi : i ≤ m+2) :
    Disjoint (panel m L a d j i) (dock L d t T) := by
  rw [panel,copy,dock,StrictTree.move_hull (side_rigid L d),StrictTree.move_hull (side_rigid L d)]
  exact Set.disjoint_image_of_injective (StrictTree.move_injective (side_rigid L d))
    (u.row_clear h near j hi)

end VertexDecision.Ten.Opening
