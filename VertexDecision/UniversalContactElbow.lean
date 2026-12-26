import VertexDecision.UniversalContactPanel
import VertexDecision.UniversalContactShort
import VertexDecision.UniversalElbow

noncomputable section
namespace VertexDecision.Ten.Contact
open Flare End

variable {d δ j t s : ℝ} {S : Set V2}

open Lock Universal Universal.Lattice

variable {u : ℤ} {o : XY} {p : V2}

theorem upper_keeps (hu : 10^9 ≤ u) (a : Range d (rate u^2)) (atP : At u o p) :
    ∀ k ∈ Member.keep u o .top,
      ∃ z, At u k z ∧ z ∈ convexHull ℝ (tipAt d (rate u^2) p (-E) (-N)) := by
  have h := positive hu
  have t := tiny hu
  obtain ⟨l,r,b⟩ := tip_pts a t.1 t.2 (Lock.Plate.axes_neg Lock.Plate.axes_std) p
  intro k hk
  simp only [Member.keep,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact ⟨_,atP,l⟩
  · refine ⟨_,atP.add ((half_ok u).xy (halfRate_ok h)),?_⟩
    convert b using 1
    ext <;> simp [E,N]; ring
  · refine ⟨_,atP.add ((half_ok u).neg.xy (halfRate_ok h)),?_⟩
    convert r using 1
    ext <;> simp [E,N]; ring
  refine ⟨_,atP.add ((LR.zero u).xy (reach_ok h)),subset_convexHull ℝ _ ?_⟩
  convert tip_rear d (rate u^2) p (-E) (-N) using 1
  ext <;> simp [rear,N]; ring

theorem lower_keeps (hu : 10^9 ≤ u) (a : Range d (rate u^2)) (atP : At u o p) :
    ∀ k ∈ Member.keep u o .low,
      ∃ z, At u k z ∧ z ∈ convexHull ℝ (mobile d (rate u^2) (Universal.second p (rate u))) := by
  have h := positive hu
  have t := tiny hu
  have v := second_ok h atP
  obtain ⟨l,r,b⟩ := tip_pts a t.1 t.2 Lock.Plate.axes_std (Universal.second p (rate u))
  intro k hk
  simp only [Member.keep,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact ⟨_,v,l⟩
  · refine ⟨_,v.add ((half_ok u).xy (halfRate_ok h).neg),?_⟩
    change _ ∈ convexHull ℝ (tipAt _ _ _ E N)
    convert r using 1
    ext <;> simp [E,N]; ring
  · refine ⟨_,v.add ((half_ok u).neg.xy (halfRate_ok h).neg),?_⟩
    change _ ∈ convexHull ℝ (tipAt _ _ _ E N)
    convert b using 1
    ext <;> simp [E,N]; ring
  refine ⟨_,v.sub ((LR.zero u).xy (reach_ok h)),subset_convexHull ℝ _ ?_⟩
  unfold mobile
  convert tip_rear d (rate u^2) (Universal.second p (rate u)) E N using 1
  ext <;> simp [rear,N]; ring

theorem rods_keep (hu : 0 < u) (o : XY) (h : ℝ) (i : Member) (l : i = .first ∨ i = .last) :
    ∀ k ∈ Member.keep u o i, ∃ z, At u k z ∧ z ∈ shortLink (rate u) h := by
  intro k hk
  have e : k = 0 ∨ k = Member.diag u := by
    rcases l with rfl|rfl <;> simpa only [Member.keep,List.mem_cons,List.not_mem_nil,or_false] using hk
  rcases e with rfl|rfl
  · exact ⟨_,At.zero u,(rod_pins _ _ _).1⟩
  exact ⟨_,(square_ok hu).xy (square_ok hu).neg,(rod_pins _ _ _).2⟩

theorem assembled (hu : 10^9 ≤ u) (a : Range d (rate u^2))
    (x : |p.1| ≤ rate u^2/100) (y : |p.2+2*rate u^2| ≤ rate u^2/100) :
    let s := rate u
    let h := (delta s)^2
    ∃ b, StrictTether d s h p b ∧ Lock.Plate.marked s h b p (Lock.Plate.path b p) ∧
      convexHull ℝ (Lock.Plate.placed 0 b h) ∩ convexHull ℝ (Lock.Plate.placed b p h) = {b} ∧
      convexHull ℝ (Lock.Plate.placed b p h) ∩ convexHull ℝ (mobile d (s^2) p) = {p} ∧
      Disjoint (convexHull ℝ (Lock.Plate.placed b p h)) (convexHull ℝ (fixed d (s^2))) := by
  have t := tiny hu
  have z : |(delta (rate u))^2| ≤ 1/10 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact t.tolerance.2.2.2.trans (by norm_num)
  obtain ⟨b,k⟩ := strict_links a t.1 z x y
  exact ⟨b,k,k.orient.1,k.orient.2.2.2⟩

end VertexDecision.Ten.Contact
