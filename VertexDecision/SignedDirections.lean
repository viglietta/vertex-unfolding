import VertexDecision.BandScan

noncomputable section
namespace VertexDecision.Cap.Pins.Catalog
open Flare Tilt Scan
open scoped Classical

variable {U K R : Type} [Fintype R] [DecidableEq R] [DecidableEq U]
variable {A : Pins U K R} {C : R → P2} (X : Finset P2)

def signs : Signs := (X ×ˢ X.powerset).filter fun z => 0 < (normal z.1 z.2).2

theorem signed_direction {B : ℚ} (lim : Limits X B) (a : ∀ i, C i ∈ X)
    (h : A.ConvexRows (real2 ∘ C)) (g : A.DistinctX (real2 ∘ C)) :
    ∃ N, A.Supports (real2 ∘ C) N B ∧
       signed A.owner C (signs X) B = guide (real2 ∘ C) N B := by
  let S := sides A.owner C
  have sub (p : R) : S p ⊆ X := by
    intro y f
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp f
    exact a j
  let N (p : R) := normal (C p) (S p)
  have ok (p : R) : Exposed (C p) (S p) (N p) := by
    obtain ⟨n,k,e⟩ := A.exposed_corner (real2 ∘ C) h g p
    have good : ∃ n, Exposed (C p) (S p) n := by
      refine ⟨n,k,?_⟩
      intro y hy
      obtain ⟨j,t,rfl⟩ := Finset.mem_image.mp hy
      exact e j (Finset.mem_filter.mp t).2.1 (Finset.mem_filter.mp t).2.2
    unfold N normal
    rw [dite_eq_left good]
    exact good.choose_spec
  refine ⟨N,⟨lim.1,fun i => (ok i).1,fun i => lim.2.1 _ (a i) (S i) (sub i),
    fun i j => lim.2.2 _ (a i) _ (a j),?_⟩,?_⟩
  · exact fun p x u e => (ok p).2 (C x)
      (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,e⟩,rfl⟩)
  · funext p
    have eq : (C p,S p) ∈ signs X ↔ 0 < (N p).2 :=
      ⟨fun t => (Finset.mem_filter.mp t).2,fun t => Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨a p,Finset.mem_powerset.mpr (sub p)⟩,t⟩⟩
    have ord : Finset.univ.filter (fun j => (C p).1 < (C j).1) =
        Finset.univ.filter (fun j => ((real2 ∘ C) p).1 < ((real2 ∘ C) j).1) := by
      ext j
      simp [real2]
    simp only [signed,guide,height,taller,ord,← eq,S]

end VertexDecision.Cap.Pins.Catalog
