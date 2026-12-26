import VertexDecision.Anchors

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate
open Slide (Axes)

structure Motion where
  shift : V2
  u : V2
  v : V2
  basis : Axes u v

namespace Motion

def go (m : Motion) := world m.shift m.u m.v
def vec (m : Motion) := place m.u m.v
def back (m : Motion) := localAt m.u m.v m.shift

theorem invert (m : Motion) (z : V2) : m.back (m.go z) = z := localAt_place m.basis z
theorem restore (m : Motion) (z : V2) : m.go (m.back z) = z := localAt_inverse m.basis z

@[simp] theorem zero_vec (m : Motion) : m.vec 0 = 0 := by simp [vec,place]

@[simp] theorem neg_vec (m : Motion) (z : V2) : m.vec (-z) = -m.vec z := by
  simp [vec,place,add_comm]

theorem physical_map (m : Motion) (z a b q : V2) :
    m.go (physical z a b q) = physical (m.go z) (m.vec a) (m.vec b) q := by
  apply Prod.ext <;> simp [go,vec,world,physical,place] <;> ring

theorem reorient (w : Pole) {x y : V2} (h : Axes x y) :
    ∃ u v, Axes u v ∧ place u v (east w).unit = x ∧ place u v w.unit = y := by
  have q : Axes y (-x) := by
    obtain ⟨i,j,k⟩ := h
    refine ⟨j,by simpa [sq2,dot2] using i,?_⟩
    simp [dot2] at k ⊢
    linarith
  cases w
  · exact ⟨x,y,h,by simp [east,Pole.unit,E,place],by simp [Pole.unit,N,place]⟩
  · exact ⟨-x,-y,axes_neg h,by simp [east,Pole.unit,E,place],by simp [Pole.unit,N,place]⟩
  · exact ⟨-y,- -x,axes_neg q,by simp [east,Pole.unit,N,place],by simp [Pole.unit,E,place]⟩
  · exact ⟨y,-x,q,by simp [east,Pole.unit,N,place],by simp [Pole.unit,E,place]⟩

theorem between (w : Pole) (p q : V2) {x y : V2} (h : Axes x y) :
    ∃ m : Motion, m.go p = q ∧ m.vec (east w).unit = x ∧ m.vec w.unit = y := by
  obtain ⟨u,v,k,a,b⟩ := reorient w h
  exact ⟨⟨q-place u v p,u,v,k⟩,sub_add_cancel _ _,a,b⟩

end Motion

def Placed (s : ℝ) (d : Descriptor) (a : Post) (f : V2 → V2) (m : Motion) :=
  ∀ z ∈ d.cornerSet s, f z = m.go (a.placeAt z)

variable {s : ℝ} {d e : Descriptor} {a b : Post} {f g : V2 → V2}
    {u v : Pole} {m : Motion} {x y c h : V2}

theorem placed_iff (u : Pole) : Placed s d a f m ↔
    ∀ z ∈ Side d s u, f (quarter u z) = m.go (a.placeAt (quarter u z)) := by
  refine ⟨fun t z hz => t _ hz,?_⟩
  intro t z hz
  obtain ⟨i,rfl⟩ := (quarter_inv u).surjective z
  exact t i hz

theorem find_motion (a : Post) (h : Coherent s d e f g u v) : ∃ m : Motion, Placed s d a f m := by
  obtain ⟨x,y,axes,i,_⟩ := h
  obtain ⟨m,p,q,r⟩ := Motion.between (a.frame u) (a.pivot u) (f (quarter u 0)) axes
  refine ⟨m,(placed_iff u).mpr ?_⟩
  intro z hz
  rw [i _ hz,Post.physical_at,Motion.physical_map,p,q,r]

private theorem read_axes (pos : 0 < s)
    (i : place x y (short s) = place c h (short s))
    (j : place x y (shortBack s) = place c h (shortBack s)) : x=c ∧ y=h := by
  have eq : eta s • y = eta s • h := by
    have r (p q : V2) : eta s • q =
        (1-tau s) • place p q (short s) - place p q (shortBack s) := by
      apply Prod.ext <;> simp [place,short,shortBack] <;> ring
    rw [r x y,r c h,i,j]
  have k : y=h := smul_right_injective _ (by unfold eta; positivity : eta s ≠ 0) eq
  exact ⟨by simpa [place,short,k] using i,k⟩

theorem side_corners (valid : d.admissible) (bond : d.bonded u = true) (s : ℝ) :
    0 ∈ Side d s u ∧ short s ∈ Side d s u ∧ shortBack s ∈ Side d s u := by
  obtain ⟨p,_,z⟩ := reframe valid bond s
  rw [←z]
  exact ⟨contains s p (by simp [reference]),contains s p (by simp [reference]),
    contains s p (by simp [reference])⟩

theorem propagate (pos : 0 < s) (valid : d.admissible) (bond : d.bonded u = true)
    (contact : a.contact b u v) (align : Coherent s d e f g u v) (first : Placed s d a f m) :
    Placed s e b g m := by
  obtain ⟨x,y,_,i,j⟩ := align
  obtain ⟨o,l,r⟩ := side_corners valid bond s
  have pivot := (placed_iff u).mp first 0 o
  rw [Post.placeAt_pin] at pivot
  have eq (z : V2) (hz : z ∈ Side d s u) :
      place x y z = place (m.vec (east (a.frame u)).unit) (m.vec (a.frame u).unit) z := by
    have h := (i z hz).symm.trans ((placed_iff u).mp first z hz)
    rw [Post.physical_at,Motion.physical_map,pivot] at h
    exact smul_right_injective _ (by norm_num : (2/5:ℝ) ≠ 0) (add_left_cancel h)
  obtain ⟨rfl,rfl⟩ := read_axes pos (eq _ l) (eq _ r)
  apply (placed_iff v).mpr
  intro z hz
  rw [j _ hz,Post.pair contact,Motion.physical_map,pivot,Motion.neg_vec,Motion.neg_vec]

end VertexDecision.Trace.Build
