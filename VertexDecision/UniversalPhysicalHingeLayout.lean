import VertexDecision.UniversalPhysicalHingeTurn

noncomputable section
namespace VertexDecision.Universal.PhysicalHinge
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (Member rate read unit)
open Ten Ten.Contact Ten.End
open Lock

variable {d δ s h : ℝ} {p b o l r : V2} {u : ℤ}

open Branches
open Ten.World (Pose)

variable {X Y : Pose}

theorem transformed (dl : FitsLink s h (o+l) 0 b X)
    (dr : FitsLink s h (o+l) b p Y) (e : o+l+p = second o s+r) (i : Member) :
    (assembly l r X Y i).view '' stock d s h o i = (o+l+·) '' draw d s h p b i := by
  cases i with
  | first => exact dl.material
  | last => exact dr.material
  | top =>
    simp only [assembly,stock,draw,Contact.fixed,tipAt,Set.image_image]
    apply Set.image_congr
    intro x _
    rw [shift_view]
    ext <;> simp [Contact.centered,Lock.Plate.world] <;> ring
  | low =>
    simp only [assembly,stock,draw,mobile,tipAt,Set.image_image]
    apply Set.image_congr
    intro x _
    rw [shift_view,Contact.centered,Contact.centered,Lock.Plate.world,Lock.Plate.world]
    rw [show p = second o s+r-(o+l) by rw [← e,add_sub_cancel_left]]
    abel
  | upperKey =>
    simp only [assembly,stock,draw,above,Set.image_image]
    apply Set.image_congr
    intro x _
    rw [shift_view]
    abel
  | lowerKey =>
    simp only [assembly,stock,draw,below,Set.image_image]
    apply Set.image_congr
    intro x _
    rw [shift_view,show p = second o s+r-(o+l) by rw [← e,add_sub_cancel_left]]
    abel

structure Layout (d s h : ℝ) (o l r c : V2) (Z : Member → Pose) : Prop where
  direct : ∀ i, Direct (Z i)
  side : ∀ up k, Z (socket up k) = shift (if up then l else r)
  tip : (Z .first).view 0 = o+l
  elbow : (Z .first).view (lengthVec s) = c
  joint : (Z .last).view 0 = c
  foot : (Z .last).view (lengthVec s) = second o s+r
  separate : ∀ i j, i ≠ j →
    convexHull ℝ ((Z i).view '' stock d s h o i) ∩ convexHull ℝ ((Z j).view '' stock d s h o j) =
      touch (o+l) c (second o s+r) i j

theorem strict_placement (a : Range d (s^2)) (pos : 0 < s) (sm : |h| ≤ 1/10) (o : V2)
    (g : Slide.Near (s^2/100) (r-l)) :
    ∃ c Z, Layout d s h o l r c Z := by
  let p := second o s+r-(o+l)
  have e : o+l+p = second o s+r := add_sub_cancel _ _
  have x : |p.1| ≤ s^2/100 := by
    convert g.1 using 2
    simp [p,second]
  have y : |p.2+2*s^2| ≤ s^2/100 := by
    convert g.2 using 2
    simp [p,second]
    ring
  obtain ⟨b,t⟩ := strict_links a pos sm x y
  obtain ⟨X,dl⟩ := turn_link (h:=h) pos (o+l) t.upper.length
  obtain ⟨Y,dr⟩ := turn_link (h:=h) pos (o+l) t.orient.1.length
  refine ⟨o+l+b,assembly l r X Y,fun i => assembly_direct i dl.direct dr.direct,?_,
    dl.front.trans (add_zero _),dl.back,dr.front,dr.back.trans e,?_⟩
  · intro up k
    cases up <;> cases k <;> rfl
  intro i j ne
  rw [transformed dl dr e,transformed dl dr e,global_clean a x t _ _ _ ne,e]

end VertexDecision.Universal.PhysicalHinge
