import VertexDecision.PlaneTest
import Mathlib.Analysis.Convex.Topology

noncomputable section
namespace VertexDecision.StrictTree
open Flare

def Gap (S T : Set V2) : Prop :=
  ∃ (n : V2) (r : ℝ), (∀ x ∈ S, dot2 n x < r) ∧ (∀ x ∈ T, r < dot2 n x)

theorem gap_iff {S T : Set V2} (s : S.Finite) (t : T.Finite) :
    Gap S T ↔ Disjoint (convexHull ℝ S) (convexHull ℝ T) := by
  constructor
  · rintro ⟨n,r,left,right⟩
    have lin : IsLinearMap ℝ (dot2 n) := by
      constructor
      · intro a b
        simp [dot2]
        ring
      intro a b
      simp [dot2]
      ring
    have l : convexHull ℝ S ⊆ {x | dot2 n x < r} :=
      convexHull_min (fun x e => left x e) (convex_halfSpace_lt lin r)
    have u : convexHull ℝ T ⊆ {x | r < dot2 n x} :=
      convexHull_min (fun x e => right x e) (convex_halfSpace_gt lin r)
    exact Set.disjoint_left.mpr fun x a b => (lt_asymm (show dot2 n x < r from l a) (u b))
  intro h
  obtain ⟨f,u,v,l,e,r⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ S) (s.isCompact_convexHull ℝ) (convex_convexHull ℝ T)
    (t.isCompact_convexHull ℝ).isClosed h
  let n : V2 := (f (1,0), f (0,1))
  have coord (p : V2) : dot2 n p = f p := by
    have b : p.1 • ((1,0) : V2) + p.2 • ((0,1) : V2) = p := by
      ext <;> simp
    calc
      dot2 n p = f (p.1 • ((1,0) : V2) + p.2 • ((0,1) : V2)) := by
        rw [map_add,map_smul,map_smul]
        simp only [dot2,n,smul_eq_mul]
        ring
      _ = _ := congrArg f b
  exact ⟨n,u,fun x hx => (coord x).trans_lt (l x (subset_convexHull ℝ S hx)),
    fun x hx => (e.trans (r x (subset_convexHull ℝ T hx))).trans_eq (coord x).symm⟩

private theorem radial {p x : V2} {S : Set V2} (a : S.Nonempty)
    (h : x ∈ convexHull ℝ (insert p S)) :
    ∃ y ∈ convexHull ℝ S, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t) • p + t • y = x := by
  let C := convexHull ℝ S
  let H := {z : V2 | ∃ y ∈ C, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t) • p + t • y = z}
  have cover : insert p S ⊆ H := by
    rintro z (rfl|hz)
    · obtain ⟨y,hy⟩ := a
      exact ⟨y,subset_convexHull ℝ S hy,0,le_rfl,zero_le_one,by simp⟩
    exact ⟨z,subset_convexHull ℝ S hz,1,zero_le_one,le_rfl,by simp⟩
  have con : Convex ℝ H := by
    rintro _ ⟨y,hy,t,ht,tu,rfl⟩ _ ⟨z,hz,s,hs,su,rfl⟩ u v hu hv e
    obtain ⟨w,hw,eq⟩ := (convex_convexHull ℝ S).exists_mem_add_smul_eq hy hz
      (mul_nonneg hu ht) (mul_nonneg hv hs)
    refine ⟨w,hw,u*t+v*s,by positivity,?_,?_⟩
    · nlinarith only [hu,hv,tu,su,e]
    rw [eq,show 1-(u*t+v*s) = u*(1-t)+v*(1-s) by linarith only [e]]
    module
  exact convexHull_min cover con h

private theorem within {x y p : V2} {s t : ℝ} {H : Set V2} (C : Convex ℝ H)
    (hp : p ∈ H) (hx : x ∈ H) (hs : 0 < s) (ht : 0 ≤ t) (le : t ≤ s)
    (e : (1-t) • p + t • x = (1-s) • p + s • y) : y ∈ H := by
  have mem := C hp hx (sub_nonneg.mpr ((div_le_one hs).mpr le))
    (div_nonneg ht hs.le) (sub_add_cancel 1 (t/s))
  have eq : (1-t/s) • p + (t/s) • x = y := by
    have hit : s • ((1-t/s) • p + (t/s) • x) = s • y := by
      rw [smul_add,smul_smul,smul_smul,mul_sub,mul_one,mul_div_cancel₀ _ hs.ne']
      have q := congrArg (fun z : V2 => z - (1-s) • p) e
      simp only [add_sub_cancel_left] at q
      rw [← q]
      module
    have m := congrArg (fun z : V2 => s⁻¹ • z) hit
    simpa [inv_smul_smul₀ hs.ne'] using m
  rwa [eq] at mem

def PinTest (S T : Set V2) (p : V2) : Prop :=
  Gap S (insert p T) ∧ Gap T (insert p S)

theorem pin_iff {S T : Set V2} {p : V2} (s : S.Finite) (t : T.Finite)
    (ns : S.Nonempty) (nt : T.Nonempty)
    (a : p ∉ convexHull ℝ S) (b : p ∉ convexHull ℝ T) :
    PinTest S T p ↔ convexHull ℝ (insert p S) ∩ convexHull ℝ (insert p T) = {p} := by
  have l : p ∈ convexHull ℝ (insert p S) := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have r : p ∈ convexHull ℝ (insert p T) := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have sub (A : Set V2) : convexHull ℝ A ⊆ convexHull ℝ (insert p A) :=
    convexHull_mono (Set.subset_insert p A)
  rw [PinTest,gap_iff s (t.insert p),gap_iff t (s.insert p)]
  constructor
  · rintro ⟨st,ts⟩
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨l,r⟩)
    rintro x ⟨u,v⟩
    obtain ⟨y,hy,i,hi,_,e⟩ := radial ns u
    obtain ⟨z,hz,j,hj,_,f⟩ := radial nt v
    rcases hi.eq_or_lt with eq|ip
    · rw [← eq] at e
      simpa using e.symm
    rcases hj.eq_or_lt with eq|jp
    · rw [← eq] at f
      simpa using f.symm
    rcases le_total i j with le|le
    · exact False.elim (Set.disjoint_left.mp ts hz (within (convex_convexHull ℝ _)
        l (sub S hy) jp hi le (e.trans f.symm)))
    exact False.elim (Set.disjoint_left.mp st hy (within (convex_convexHull ℝ _)
      r (sub T hz) ip hj le (f.trans e.symm)))
  intro eq
  constructor
  · apply Set.disjoint_left.mpr
    intro x hx hy
    have e : x ∈ ({p} : Set V2) := eq ▸ (show x ∈ convexHull ℝ (insert p S) ∩
      convexHull ℝ (insert p T) from ⟨sub S hx,hy⟩)
    exact a ((Set.mem_singleton_iff.mp e) ▸ hx)
  apply Set.disjoint_left.mpr
  intro x hx hy
  have e : x ∈ ({p} : Set V2) := eq ▸ (show x ∈ convexHull ℝ (insert p S) ∩
    convexHull ℝ (insert p T) from ⟨hy,sub T hx⟩)
  exact b ((Set.mem_singleton_iff.mp e) ▸ hx)

end VertexDecision.StrictTree
