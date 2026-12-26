import VertexDecision.UniversalBarPath

noncomputable section
namespace VertexDecision.Universal.Bar
open Flare Lock Node
open Trace.Build (Motion)

variable {F : Type} {D : Board F} {M : F → Motion} {s : ℤ}

def units (s : ℤ) : ℝ := 10000000*s
def localPoint (p : XY) : V2 := (p.1/10000000,p.2/10000000)

structure Install (D : Board F) (s : ℤ) where
  node : Node ↪ F
  offset : Node → XY
  pos : 0 < s
  control : ∀ i, ∀ p ∈ keep i, point s (offset i) p ∈ D.corners (node i)
  pins : ∀ i, i ≠ stem → link node s offset i ∈ D.pins
  welds : ∀ i, i ≠ stem → (node (parent i),node i) ∈ D.welds ∨
    (node i,node (parent i)) ∈ D.welds

def standard (pos : 0 < s) : Install (model s) s where
  node := Function.Embedding.refl _
  offset := fun _ => 0
  pos := pos
  control _ _ w := List.mem_map_of_mem w
  pins i h := List.mem_map_of_mem ((member i).mpr h)
  welds i h := .inl (List.mem_map_of_mem ((member i).mpr h))

private theorem rescale {A B : Set V2} (h : Apart A B) {r : ℝ} (hr : 0 < r) :
    Apart ((fun z => r • z) '' A) ((fun z => r • z) '' B) := by
  have eq (n z : V2) : dot2 n (r • z) = r * dot2 n z := by simp [dot2]; ring
  have f (C : Set V2) (t : Flat C) : Flat ((fun z => r • z) '' C) := by
    obtain ⟨n,b,k,g⟩ := t
    refine ⟨n,r*b,k,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [eq,g z hz]
  rcases h with a|b|⟨n,b,k,p,q⟩
  · exact .inl (f _ a)
  · exact .inr (.inl (f _ b))
  refine .inr (.inr ⟨n,r*b,k,?_,?_⟩)
  · rintro _ ⟨z,hz,rfl⟩
    rw [eq]
    exact mul_le_mul_of_nonneg_left (p _ hz) hr.le
  rintro _ ⟨z,hz,rfl⟩
  rw [eq]
  exact mul_le_mul_of_nonneg_left (q _ hz) hr.le

namespace Install

variable (w : Install D s)

theorem positive (w : Install D s) : 0 < units s := by
  have := w.pos
  unfold units
  positivity

def frame (M : F → Motion) (i : Node) : Motion :=
  let a := M (w.node i)
  ⟨a.go (realPt (w.offset i)),a.u,a.v,a.basis⟩

theorem frame_point (M : F → Motion) (i : Node) (p : XY) :
    (M (w.node i)).go (realPt (point s (w.offset i) p)) =
      (w.frame M i).go (units s • localPoint p) := by
  apply Prod.ext <;> simp [Motion.go,Plate.world,place,frame,units,point,realPt,localPoint] <;> ring

theorem same (h : D.rigid M) (i : Node) : w.frame M i = w.frame M stem := by
  apply upward (P:=fun j => w.frame M j = w.frame M stem) rfl _ i
  intro j hj ih
  have p := h.1.1 _ (w.pins j hj)
  change (M (w.node (parent j))).go (realPt (point s (w.offset (parent j)) (joint j))) =
    (M (w.node j)).go (realPt (point s (w.offset j) (joint j))) at p
  rw [w.frame_point,w.frame_point] at p
  have a : (w.frame M (parent j)).u = (w.frame M j).u ∧
      (w.frame M (parent j)).v = (w.frame M j).v := by
    rcases w.welds j hj with k|k
    · exact h.2 _ k
    exact ⟨(h.2 _ k).1.symm,(h.2 _ k).2.symm⟩
  rw [Motion.go,Motion.go,Plate.world,Plate.world,a.1,a.2] at p
  have eq := add_right_cancel p
  rw [← ih]
  generalize w.frame M (parent j) = b, w.frame M j = c at a eq ⊢
  cases b
  cases c
  obtain ⟨u,v⟩ := a
  simp only at u v eq
  congr <;> symm <;> assumption

def chart (M : F → Motion) (z : V2) : V2 :=
  (units s)⁻¹ • (w.frame M stem).back z

def view (M : F → Motion) (i : F) (p : XY) := w.chart M ((M i).go (realPt p))

def area (M : F → Motion) (i : F) : Set V2 :=
  w.chart M '' placed (M i) (D.corners i)

theorem atPoint (h : D.rigid M) (i : Node) (p : XY) :
    w.view M (w.node i) (point s (w.offset i) p) = localPoint p := by
  rw [view,chart,w.frame_point,w.same h i,Motion.invert,inv_smul_smul₀ w.positive.ne']

theorem within (M : F → Motion) {i : F} {p : XY} (hp : p ∈ D.corners i) :
    w.view M i p ∈ w.area M i := ⟨_,⟨_,hp,rfl⟩,rfl⟩

theorem includes (h : D.rigid M) {i : Node} {p : XY} (hp : p ∈ keep i) :
    localPoint p ∈ w.area M (w.node i) := by
  rw [← w.atPoint h i]
  exact w.within M (w.control _ _ hp)

theorem distance (M : F → Motion) (i : F) (p q : XY) :
    sq2 (w.view M i p - w.view M i q) =
      ((units s)⁻¹)^2 * sq2 (realPt p - realPt q) := by
  have eq (x : V2) : sq2 ((units s)⁻¹ • x) = ((units s)⁻¹)^2 * sq2 x := by
    simp [sq2,dot2]; ring
  rw [view,view,chart,chart,← smul_sub,eq]
  simp only [Motion.back,Motion.go,localAt_dist (w.frame M stem).basis,
    Plate.world_dist (M i).basis]

theorem apart (h : D.layout M) {i j : F} (ne : i ≠ j) :
    Apart (w.area M i) (w.area M j) := by
  have a := (separation_iff _ _).mp (h.2 i j ne)
  have b := localAt_apart (p:=(w.frame M stem).shift) (w.frame M stem).basis a
  have r := rescale b (inv_pos.mpr w.positive)
  rw [Set.image_image,Set.image_image] at r
  exact r

end Install
end VertexDecision.Universal.Bar
