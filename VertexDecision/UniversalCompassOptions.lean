import VertexDecision.UniversalCompassIndex

noncomputable section
namespace VertexDecision.Universal.Compass
open Flare Tilt VertexDecision.Dyadic SmallRoot
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Pins Branches

variable {U K R : Type} {A : Pins U K R} {P : A.Ancestry}
    {C M : R → P2} {w : U → ℝ}

variable [Fintype R]

def allCuts (C : R → P2) := Finset.univ.image (atom C)

theorem complete (C : R → P2) : contains C (allCuts C) := by
  intro x y c hc
  obtain ⟨u,v,i,j,rfl⟩ : ∃ u v i j, c = limit C u v i j := by
    rcases hc with rfl|t
    · exact ⟨x,x,x,x,by simp [limit,ratio]⟩
    exact t
  have h (b : Bool) (k : Fin 3) :
      atom C ((b,k),(x,y),(u,v),(i,j)) ∈ allCuts C :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact ⟨⟨h false 0,h false 1,h false 2⟩,h true 0,h true 1,h true 2⟩

def imageAt (C : R → P2) (p : Bool × ℚ) (x : R) := spin p.2 (signed p.1 (C x))

theorem attainable {n : ℕ} (sizes : ∀ x, SmallRat2 n (real2 (C x)))
    (h : A.ConvexRows (real2 ∘ C)) (a : Prototype P M w) (m : A.Same C M)
    (d : A.DistinctX (real2 ∘ M)) (fall : A.Descends M) (v : U) :
    ∃ k, Local P C v (real2 ∘ imageAt C (direction n C k)) := by
  obtain ⟨b,t,q⟩ := starts h a m d fall v
  let x := A.root
  let i : Index R := ((true,0),(x,x),(x,x),(x,x))
  have z : (allCuts C).Nonempty := ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have ready : ∀ e ∈ allCuts C, e.ready (magnitude n) := by
    intro e k
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp k
    exact measured sizes r
  have same : ∀ e ∈ allCuts C, e.rank = level := by
    intro e k
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp k
    exact height C r
  obtain ⟨e,k,r,l⟩ := sample _ z t ready same
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp k
  refine ⟨((b,r),j),?_⟩
  apply (q.stable (complete C) l).agree
  intro x y _ _
  simp only [Function.comp_apply,direction,imageAt,spin_cast,place]

def candidates (l : List R) : List (Trial R) :=
  let p := l.product l
  let z := [false,true]
  (z.product z).product ((z.product (List.finRange 3)).product (p.product (p.product p)))

omit [Fintype R] in
theorem covered {l : List R} (h : ∀ x, x ∈ l) (k : Trial R) : k ∈ candidates l := by
  have z (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have p (i : R × R) : i ∈ l.product l := List.mem_product.mpr ⟨h i.1,h i.2⟩
  exact List.mem_product.mpr ⟨List.mem_product.mpr ⟨z _,z _⟩,List.mem_product.mpr
    ⟨List.mem_product.mpr ⟨z _,List.mem_finRange _⟩,List.mem_product.mpr
      ⟨p _,List.mem_product.mpr ⟨p _,p _⟩⟩⟩⟩

end VertexDecision.Universal.Compass
