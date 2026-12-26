import VertexDecision.UniversalRampFront

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Branches Flare Outline DiskSection Cap.Links WallLine
open scoped Classical
section
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} {C g : R → V2} {t B : ℝ}
local notation "a" => A.plates.start
local notation "b" => A.root
variable {S : V3 → Prop} {P Q : V3} {m : FaceTriple} {i : Bool} {o v : V2} {f : V3 → V2}

private theorem half {Y : Set V2} {p : V2 → ℝ} (l : Slice.Flat p)
    (e : ∀ x ∈ Y, 0 ≤ p x) {z : V2} (hz : z ∈ convexHull ℝ Y) : 0 ≤ p z :=
  (Slice.high _ l Y Set.univ (fun x h => ⟨e x h,fun _ => Set.mem_univ _⟩) hz).1

private theorem above {Y : Set V2} {p : V2 → ℝ} (l : Slice.Flat p)
    (e : ∀ x ∈ Y, 0 < p x) {z : V2} (hz : z ∈ convexHull ℝ Y) : 0 < p z := by
  obtain ⟨s,q⟩ := Slice.high _ l Y ∅
    (fun x h => ⟨(e x h).le,fun k => ((e x h).ne' k).elim⟩) hz
  exact lt_of_le_of_ne s (fun eq => by simpa using q eq.symm)

private theorem peak {Y : Set V2} {p : V2 → ℝ} (l : Slice.Flat p) (r : V2)
    (e : ∀ x ∈ Y, 0 ≤ p x ∧ (p x = 0 → x = r)) {z : V2}
    (hz : z ∈ convexHull ℝ Y) : 0 ≤ p z ∧ (p z = 0 → z = r) := by
  obtain ⟨s,q⟩ := Slice.high _ l Y {r} e hz
  exact ⟨s,fun k => by simpa using q k⟩

private theorem yflat (r : ℝ) : Slice.Flat (fun x => x.2-r) := by
  simpa [dot2] using Slice.linear (0,1) r

private theorem xflat (r : ℝ) : Slice.Flat (fun x => x.1-r) := by
  simpa [dot2] using Slice.linear (1,0) r

theorem Gate.below (w : Gate S P Q i o v B m f) {z : V2} (hz : z ∈ polygon S f) :
    z.2 ≤ o.2 ∧ (z.2 = o.2 → z = o) := by
  have q : ∀ z ∈ f '' {p | S p}, 0 ≤ -(z.2-o.2) ∧ (-(z.2-o.2)=0 → z = o) := by
    rintro _ ⟨x,e,rfl⟩
    rcases w.lower x e with p|p
    · simp [p]
    exact ⟨by linarith only [p],by intro h; linarith only [p,h]⟩
  obtain ⟨l,r⟩ := peak (Slice.neg (yflat o.2)) o q hz
  exact ⟨by linarith only [l],fun k => r (by simp [k])⟩

theorem Gate.west (w : Gate S P Q false o v B m f) {z : V2} (hz : z ∈ polygon S f) :
    z.1 < v.1 := by
  apply sub_neg.mp
  apply neg_pos.mp
  refine above (Slice.neg (xflat v.1)) ?_ hz
  rintro _ ⟨x,e,rfl⟩
  exact neg_pos.mpr (sub_neg.mpr (w.split x e))

theorem Gate.east (w : Gate S P Q true o v B m f) {z : V2} (hz : z ∈ polygon S f) :
    v.1 ≤ z.1 := by
  apply sub_nonneg.mp
  refine half (xflat v.1) ?_ hz
  rintro _ ⟨x,e,rfl⟩
  exact sub_nonneg.mpr (w.split x e)

theorem Gate.score (w : Gate S P Q i o v B m f) {z : V2} (hz : z ∈ polygon S f) :
    polarity i*(z.1-o.1) ≤ polarity i*((f Q).1-o.1) := by
  let p := fun x : V2 => polarity i*((f Q).1-o.1)-polarity i*(x.1-o.1)
  have l : Slice.Flat p := by
    intro x y u w k
    simp only [p,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linear_combination -polarity i*(f Q).1*k
  apply sub_nonneg.mp
  refine half l ?_ hz
  rintro _ ⟨x,e,rfl⟩
  exact sub_nonneg.mpr (w.support x e)

variable (s : South A g t) (q : A.Clean C g)
local notation "GateAt" => Gate S P Q i (g (rootPin A i)) (g b) B m f

include s q in
theorem South.touch (w : GateAt) :
    A.printFace g (A.owner b) ∩ polygon S f = {g (rootPin A i)} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨subset_convexHull ℝ _ ⟨_,pin_same A i,rfl⟩,
    subset_convexHull ℝ _ ⟨P,w.pin,w.atPin⟩⟩,?_⟩
  rintro z ⟨r,u⟩
  obtain ⟨l,e⟩ := w.below u
  cases i
  · change z.2 ≤ (g a).2 at l
    apply e
    apply le_antisymm l
    apply sub_nonneg.mp
    refine half (yflat (g a).2) ?_ r
    rintro _ ⟨x,_,rfl⟩
    by_cases v : x = a
    · simp [v]
    linarith only [s.low x v,s.north,s.pos]
  change z.2 ≤ (g b).2 at l
  have h := w.east u
  have sd : z.1-(g b).1 ≤ z.2-(g b).2 := by
    have ex := Slice.linear ((-1:ℝ),1) ((g b).2-(g b).1)
    suffices j : 0 ≤ dot2 ((-1:ℝ),1) z - ((g b).2-(g b).1) by
      simp only [dot2] at j
      linarith only [j]
    refine half ex ?_ r
    rintro _ ⟨x,eq,rfl⟩
    simp only [dot2]
    linarith only [s.slant q x eq]
  apply e
  change z.2 = (g b).2
  linarith only [h,sd,l]

include s in
theorem South.detached (w : GateAt) (j : U) (ne : j ≠ A.owner b) :
    Disjoint (A.printFace g j) (polygon S f) := by
  apply Set.disjoint_left.mpr
  intro z r u
  have h : (g b).2 < z.2 := by
    apply sub_pos.mp
    refine above (yflat (g b).2) ?_ r
    rintro _ ⟨x,eq,rfl⟩
    exact sub_pos.mpr (s.away x (eq ▸ ne))
  have l := (w.below u).1
  cases i
  · change z.2 ≤ (g a).2 at l
    linarith only [l,s.north,s.pos,h]
  exact h.not_ge l

variable [Fintype U] [Fintype R]

include s q in
theorem South.inside (wide : margin A C ≤ B) (i : Bool) (j : U)
    {z : V2} (h : z ∈ A.printFace g j) :
    polarity i*(z.1 - (g (rootPin A i)).1) < B := by
  let p := fun x : V2 => B - polarity i*(x.1 - (g (rootPin A i)).1)
  have l : Slice.Flat p := by
    intro x y u w k
    simp only [p,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linear_combination -(B+polarity i*(g (rootPin A i)).1)*k
  apply sub_pos.mp
  refine above l ?_ h
  rintro _ ⟨x,_,rfl⟩
  exact sub_pos.mpr (s.cover q wide x i)

end
end VertexDecision.Cap.Pins.StripCore
