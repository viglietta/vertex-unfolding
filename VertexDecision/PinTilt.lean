import VertexDecision.OpenDrawing

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt Filter _root_.Topology
open scoped Classical

variable {U K R : Type} (A : Pins U K R)

theorem glue {Z : Type} (f : R → Z)
    (j : ∀ k, f (A.pin (.inl k)) = f (A.pin (.inr k)))
    (x y : R) (h : A.point x = A.point y) : f x = f y := by
  by_cases e : x = y
  · rw [e]
  obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := A.pair x y e h
  · exact j k
  · exact (j k).symm

variable (C : R → P2) (n : U → P2)

def firstAt (k : K) := C (A.pin (.inl k))
def secondAt (k : K) := C (A.pin (.inr k))

variable [Fintype K]

local notation "L" => real2 ∘ A.firstAt C
local notation "H" => real2 ∘ A.secondAt C
local notation "N" => real2 ∘ n

def view (d : ℝ) (b : A.Bottom) :=
  onPaper A.graph L H N d (A.owner b.val) (real2 (C b.val))

def solid (d : ℝ) (b : A.Bottom) :=
  spatial A.graph L H N d (A.owner b.val) (real2 (C b.val))

theorem view_site (d : ℝ) (x : R) :
    A.view C n d (A.point x) = onPaper A.graph L H N d (A.owner x) (real2 (C x)) := by
  refine A.glue (fun y => onPaper A.graph L H N d (A.owner y) (real2 (C y))) ?_
    _ _ (A.keep_point (A.point x))
  intro k
  rw [A.first,A.second]
  exact onPaper_pin A.graph L H N A.tree d k

theorem solid_site (d : ℝ) (x : R) :
    A.solid C n d (A.point x) = spatial A.graph L H N d (A.owner x) (real2 (C x)) := by
  refine A.glue (fun y => spatial A.graph L H N d (A.owner y) (real2 (C y))) ?_
    _ _ (A.keep_point (A.point x))
  intro k
  rw [A.first,A.second]
  exact Tilt.pins A.graph L H N A.tree d k

theorem solid_distance (d : ℝ) (x y : R) (h : A.owner x = A.owner y) :
    sq3 (A.solid C n d (A.point x) - A.solid C n d (A.point y)) =
      sq2 (real2 (C x) - real2 (C y)) := by
  rw [A.solid_site,A.solid_site,h,distances]

theorem view_continuous (b : A.Bottom) :
    Continuous (fun d => A.view C n d b) := by
  have a := continuous_layout A.graph L H N (A.owner b.val) (real2 (C b.val))
  exact a.fst.prodMk a.snd.fst

theorem exact_solid (d : ℚ) :
    A.Exact (A.view C n d) (A.solid C n d) (scale (d:ℝ)) := by
  refine ⟨⟨scale d,by simp [scale]⟩,?_⟩
  intro b
  have g := actual A.graph (A.firstAt C) (A.secondAt C) n d (A.owner b.val) (C b.val)
  let z := A.graph.place (A.firstAt C) (A.secondAt C) (fun u => Tilt.plan d (n u))
    (A.owner b.val) (C b.val)
  have e : real3 z = layout A.graph L H N (d:ℝ) (A.owner b.val) (real2 (C b.val)) := by
    simp only [z,layout,Links.place,Links.displacement,map_add,map_sum,real_plan,Function.comp_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [real_plan]
  refine ⟨?_,⟨z.1,congrArg Prod.fst e⟩,⟨z.2.1,congrArg (fun w => w.2.1) e⟩⟩
  unfold solid
  rw [← g]
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩

end VertexDecision.Cap.Pins
