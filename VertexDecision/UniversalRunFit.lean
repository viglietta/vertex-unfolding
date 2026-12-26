import VertexDecision.UniversalRunLocal
import VertexDecision.UniversalRunMachine

noncomputable section
namespace VertexDecision.Universal.Stock
open Flare Tilt Ten Cap
open Ten.World (Plate)
open VertexMachine.UniversalRun (receiver)

variable {U K R : Type} {A : Pins U K R} {C g : R → V2} {k : ℝ}
  {low top : Plate A C k} {L : ℚ} {m : ℕ} {j : Bool}

def pinMatch (a b : Plate A C k) (q : P2) : Prop :=
  ∃ t : K,
    (a.loc (real2 q) = A.pin (.inl t) ∧ b.loc 0 = A.pin (.inr t)) ∨
    (a.loc (real2 q) = A.pin (.inr t) ∧ b.loc 0 = A.pin (.inl t))

structure Row (low top : Plate A C k) (L : ℚ) (m : ℕ) (j : Bool) where
  panels : ℕ → Plate A C k
  labels : ∀ i n, i < n → n ≤ m+3 → (panels i).id ≠ (panels n).id
  remote : top.id ≠ (panels (m+2)).id
  vertices : ∀ i, i ≤ m+3 → cloud (polygon L j m i) ⊆ (panels i).corners
  pins : ∀ i, i ≤ m+2 → pinMatch (panels i) (panels (i+1)) (attachment L j m i)
  terminal : (panels (m+3)).corners ⊆ cloud (polygon L j m (m+3))
  loc : ∀ i, (panels (m+3)).loc (real2 (endFace L j i)) = low.loc (real2 (base L i))

def lower (low : Plate A C k) (L : ℚ) :=
  cloud ((List.finRange 10).map (base L)) ⊆ low.corners

def Row.data (r : Row low top L m j) (h : lower low L) (big : (40000:ℚ) ≤ L) :
    World.RowData low top m L j := by
  have f : World.Layout (fun i => (r.panels i).face) m L j :=
    layout big (fun _ _ => convex_convexHull _ _)
      (fun i e => (r.vertices i e).trans (subset_convexHull ℝ _))
  refine ⟨r.panels,r.labels,?_,f.lead,f.pen,f.tail,f.connector,?_,r.remote⟩
  · intro i hi
    rw [← pinned]
    exact ⟨r.vertices i (by omega) ⟨_,exit_pin hi _ _,rfl⟩,r.pins i hi⟩
  intro z hz
  obtain ⟨q,hq,rfl⟩ := r.terminal hz
  rw [polygon,ite_eq_left rfl] at hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  rw [chart]
  exact ⟨h ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩,r.loc i⟩

structure Assembly (low top : Plate A C k) (L : ℚ) (m : ℕ) where
  big : (40000:ℚ) ≤ L
  pos : 0 < k
  base : lower low L
  upper : cloud (receiver L) ⊆ top.face
  link : pinMatch low top (0,0)
  distinct : low.id ≠ top.id
  side : ∀ j, Row low top L m j

def Assembly.joint (r : Assembly low top L m) : World.Joint low top m L := by
  have h : low.Bond top 0 := by
    refine ⟨low.origin,?_⟩
    have z := r.link
    unfold pinMatch at z
    rw [show real2 (0,0) = 0 by ext <;> simp [real2]] at z
    exact z
  refine Fabric.Slim.assemble (by exact_mod_cast r.big) r.pos h r.distinct ?_ (receives r.upper)
    ((r.side false).data r.base r.big) ((r.side true).data r.base r.big)
  intro i
  rw [← base_real]
  exact subset_convexHull ℝ _ (r.base ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩)

theorem Assembly.precision (r : Assembly low top L m) (paper : A.Copy C g) :
    ∃ X Y, low.Fits g X ∧ top.Fits g Y ∧
      ∀ i j, 9 * |World.matrix Y i j - World.matrix X i j| <
        RealSystem.Distance.accuracy (m+3) := r.joint.precision paper

end VertexDecision.Universal.Stock
