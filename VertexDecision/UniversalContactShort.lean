import VertexDecision.UniversalContactCore
import VertexDecision.LinkAxis

noncomputable section
namespace VertexDecision.Ten.Contact
open Flare End

variable {d δ j t s : ℝ} {S : Set V2}

open Lock Lock.Plate Trace Trace.Build
open scoped Classical

variable {h : ℝ} {p b : V2}

theorem reverse_label (h : ℝ) {x : V2} (hx : x ∈ outline (Plate.link h)) :
    E - x ∈ outline (Plate.link h) := by
  let r := lower (1/5)
  let l := upper (1/5)
  have n (x y : V2) : E - next h x y = next h (E-x) (E-y) := by
    ext <;> simp [E,next,perp] <;> ring
  have RL : E - r = l := by ext <;> norm_num [r,l,E,upper,lower]
  have LR : E - l = r := by ext <;> norm_num [r,l,E,upper,lower]
  change x ∈ Plate.corners [0,next h 0 r,r,next h r E,E,next h E l,l,next h l 0] at hx
  change E-x ∈ Plate.corners [0,next h 0 r,r,next h r E,E,next h E l,l,next h l 0]
  simp only [Plate.corners,Set.mem_ofPred_eq,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [n,RL,LR]

theorem reverse_placed (p b : V2) (h : ℝ) : placed p b h = placed b p h := by
  have f (p b : V2) : placed p b h ⊆ placed b p h := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨_,reverse_label h hx,?_⟩
    ext <;> simp [path,footpath,E,place,perp] <;> ring
  exact Set.Subset.antisymm (f p b) (f b p)

theorem StrictTether.orient (a : StrictTether d s h p b) :
    marked s h b p (path b p) ∧
    (∀ x y, sq2 (path 0 b x-path 0 b y) = sq2 (path 0 (lengthVec s) x-path 0 (lengthVec s) y)) ∧
    (∀ x y, sq2 (path b p x-path b p y) = sq2 (path 0 (lengthVec s) x-path 0 (lengthVec s) y)) ∧
    convexHull ℝ (placed 0 b h) ∩ convexHull ℝ (placed b p h) = {b} ∧
    convexHull ℝ (placed b p h) ∩ convexHull ℝ (mobile d (s^2) p) = {p} ∧
    Disjoint (convexHull ℝ (placed b p h)) (convexHull ℝ (fixed d (s^2))) := by
  have r := a.lower.length
  have q : sq2 (b-0) = 2*s^4 := by
    have g := a.upper.length
    simpa [sq2,dot2] using g
  rw [reverse_placed b p]
  exact ⟨path.marked _ r,short_metric s q,short_metric s r,
    (Set.inter_comm _ _).trans a.bend,(Set.inter_comm _ _).trans a.down,a.crossDown⟩

theorem fit_half (h : Tiny s) (q : ScalarQ s) :
    Lens.Fits (Descriptor.link.outlineAt s) (2*s^4) (s^2/2)
      (fun _ => s^2/2) (linkAxis s) := by
  obtain ⟨a,b,c,_,_,g⟩ := fit_link h q
  have p := h.1
  refine ⟨a,b,c,⟨9/25,by norm_num,link_width _,?_⟩,by positivity,?_⟩
  · linarith only [show 0 < s^4 by positivity]
  intro x hx y hy e
  have z (x : V2) : Descriptor.link.budget s x = linkSize s := by
    simp [Descriptor.budget,Descriptor.large,Descriptor.widthAt,min_eq_left (size_order h).2.2.1]
  have u := g x hx y hy e
  rw [z,z,min_self] at u
  rw [min_self]
  unfold linkSize at u
  linarith only [u,sq_nonneg s]

theorem both_fits (h : Tiny s) (q : ScalarQ s) :
    (Leads (linkAxis s) 0 (Descriptor.link.cornerSet s) ∧
      Lens.Fits (Descriptor.link.outlineAt s) (2*s^4) (s^2/2) (fun _ => s^2/2) (linkAxis s)) ∧
    (Leads (-(linkAxis s)) E (Descriptor.link.cornerSet s) ∧
      Lens.Fits (Descriptor.link.outlineAt s) (2*s^4) (s^2/2) (fun _ => s^2/2) (-(linkAxis s))) :=
  ⟨⟨(ends_link h).1,fit_half h q⟩,⟨(ends_link h).2,fits_flip (fit_half h q)⟩⟩

theorem tip_leads (a : Range d δ) :
    ∃ q : ℚ, 0 < q ∧ ∀ t : ℝ, 0 < t → t ≤ q →
      GoodAxis (tipPlate d δ) (End.link δ) t ∧
      ∀ i, i ≠ 6 → End.score (tipPlate d δ i) t < End.score (tipPlate d δ 6) t := by
  have st : Strict (tipPlate d δ) := (pointed_strict a).1
  obtain ⟨q,e,w⟩ := choose_axis (w:=End.link δ) st (fun i => (tether_spans a i).2)
  refine ⟨q,e,fun t p z => ⟨w t p z,?_⟩⟩
  intro i ne
  apply (w t p z).order
  have eq := (tether_marks d δ).2.2.2.2.1
  rw [eq]
  exact (tether_peak a _ (Set.mem_range_self i)).resolve_left
    (fun g => ne (st.injective (g.trans eq.symm)))

end VertexDecision.Ten.Contact
