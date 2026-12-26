import VertexDecision.UniversalJawCone
import VertexDecision.UniversalJawFit

noncomputable section
namespace VertexDecision.Universal.Jaw
open Flare Ten.End UniversalWrite
open Lock.Plate (rectangle hand)

variable {d δ h t : ℝ} {v : V2}

theorem lower_contact (a : Range d δ) (pos : 0 < h) (sm : h ≤ 1/10^16)
    (dx : |v.1| ≤ 1/10000000000) (lo : 99 ≤ v.2) (hi : v.2 ≤ 101) :
    convexHull ℝ (rectangle h v) ∩ convexHull ℝ (vertices d δ false true) = {0} := by
  have b : (0:V2) ∈ rectangle h v :=
    ⟨0,by simp [Lock.Plate.outline,Lock.Plate.corners],by simp [Lock.Plate.footpath,Lock.place]⟩
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨subset_convexHull ℝ _ b,subset_convexHull ℝ _ (pins d δ false true).2.1⟩)
  rintro z ⟨j,k⟩
  have axial (x) (e : x ∈ rectangle h v) :
      |x.1-(0:V2).1| ≤ (1/40000000000)*(x.2-(0:V2).2) := by
    simpa using narrow pos sm dx lo hi e
  have bound (x) (e : x ∈ vertices d δ false true) : dot2 (1,1/20000000000) x ≤ 0 := by
    have f := (limit a true e).2.1
    simp [hand] at f
    simp [dot2]
    linarith only [f]
  have g := hull_cone axial j
  have e := hull_bound bound k
  simp [abs_le,dot2] at g e
  apply Set.mem_singleton_iff.mpr
  apply Prod.ext <;> simp <;> linarith

theorem apart (a : Range d δ) :
    Spread (vertices d δ false true) (vertices d δ false false) 0 (1,0) := by
  refine ⟨(1,0),0,by simp [dot2],?_,?_⟩
  · intro x e
    simpa [hand,dot2] using (limit a true e).1
  intro x e
  simpa [hand,dot2] using (limit a false e).1

theorem retreat (a : Range d δ) (pos : 0 < h) (sm : h ≤ 1/10^16)
    (dx : |v.1| ≤ 1/10000000000) (lo : 99 ≤ v.2) (hi : v.2 ≤ 101) :
    Spread (rectangle h v) (vertices d δ false false) 0 (1,0) := by
  refine ⟨(1,-1/20000000000),0,by simp [dot2],?_,?_⟩
  · intro x e
    obtain ⟨l,r⟩ := abs_le.mp (narrow pos sm dx lo hi e)
    simp [dot2]
    linarith
  intro x e
  have b := (limit a false e).2.1
  simp [hand] at b
  simp [dot2]
  linarith only [b]

theorem clear (a : Range d δ) (pos : 0 < h) (sm : h ≤ 1/10^16)
    (dx : |v.1| ≤ 1/10000000000) (lo : 99 ≤ v.2) (hi : v.2 ≤ 101)
    (tpos : 0 < t) :
    let fixed := convexHull ℝ (vertices d δ false true)
    let moving := shifted (vertices d δ false false) (1,0) t
    let rod := convexHull ℝ (rectangle h v)
    rod ∩ fixed = {0} ∧ Disjoint fixed moving ∧ Disjoint rod moving := by
  refine ⟨lower_contact a pos sm dx lo hi,?_,?_⟩
  · simpa only [still] using (apart a).opened tpos
  simpa only [still] using (retreat a pos sm dx lo hi).opened tpos

end VertexDecision.Universal.Jaw
