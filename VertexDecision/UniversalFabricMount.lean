import VertexDecision.UniversalFabricGrid

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Tines
open scoped Classical

variable {p q : Pt} {L : ℝ} {T : Pose} {x : XY} {u : ℤ} {use : Pt → Prop}

theorem post (T : Pose) (L : ℝ) (hu : 0 < u) {v : Pt} {j : Option Bool}
    (h : realPt (v-p) = ray T j) :
    atCorner (shift T p) (unit u)⁻¹ (Trunk.post u p v) = point T L (pin j) := by
  change level T - Trace.center p + Lattice.read u (Trunk.post u p v) = _
  rw [(Trunk.post_ok u p v).read_eq hu,h,chosen,← add_assoc,sub_add_cancel]

theorem tip (L : ℝ) (hu : 0 < u) (f : Faces T p use) (hx : x ∈ Trunk.tips u p use) :
    ∃ j, atCorner (shift T p) (unit u)⁻¹ x = point T L (pin j) := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨a,b⟩ := List.mem_filter.mp hv
  obtain ⟨j,h⟩ := f v (Trunk.near_iff.mp a) (of_decide_eq_true b)
  exact ⟨j,post T L hu h⟩

theorem tile (big : 40000 ≤ L) (e : step p q) (flip : Bool) (hu : 0 < u)
    (f : Faces (view e flip false) p use) (hx : x ∈ Trunk.tile u p use) :
    atCorner (shift (view e flip false) p) (unit u)⁻¹ x ∈ base (view e flip false) L := by
  have ends (t : x ∈ Trunk.tips u p use) :
      atCorner (shift (view e flip false) p) (unit u)⁻¹ x ∈ base (view e flip false) L := by
    obtain ⟨j,h⟩ := tip L hu f t
    rw [h]
    exact contains _ _ _
  simp only [Trunk.tile] at hx
  split at hx
  · exact ends hx
  exact (List.mem_append.mp hx).elim ends (center_in big e flip hu)

def install {F : Type} {D : Board F} {i : F} (big : 40000 ≤ L)
    (e : step p q) (flip : Bool) (hu : 0 < u)
    (f : Faces (view e flip false) p use) (body : D.corners i ⊆ Trunk.tile u p use)
    (old : ∀ x, (i,x) ∈ Exclusive.slots D.pins → x ∈ Trunk.tips u p use) :
    Outline D u i where
  rim := outline (view e flip false) L
  origin := shift (view e flip false) p
  rich := perimeter _ big
  zero := by
    rw [corners]
    refine ⟨2,?_⟩
    simp [point,embed,Fork.tile,Fork.vertex,Lock.place]
  bound := (size _ _).le
  core x hx := by rw [corners]; exact tile big e flip hu f (body hx)
  prior x hx := by
    obtain ⟨j,h⟩ := tip L hu f (old x hx)
    rw [corners,h]
    exact Set.mem_range_self _

theorem accept_at {L : ℚ} (big : (40000:ℚ) ≤ L) (hu : 0 < u) (f : Faces T p use)
    (hx : x ∈ Trunk.tips u p use) :
    ∃ j, ∀ z ∈ Stock.shown L 0 (.inl true),
      embed (transform T j) (atCorner (shift T p) (unit u)⁻¹ x) (factor L) z ∈
        convexHull ℝ (Lock.Plate.corners (outline T L)) := by
  obtain ⟨j,h⟩ := tip L hu f hx
  exact ⟨j,by rw [h,corners]; exact held T big j⟩

theorem pose_eq {X Y : Pose} (a : X.org = Y.org) (b : X.u = Y.u) (c : X.v = Y.v) :
    X = Y := by
  cases X
  cases Y
  congr

theorem sense (e : step p q) (far : Bool) (Y : Pose) (o : Y.org = 0)
    (h : Y.v = hand (!far) (shaft p q)) : ∃ flip, view e flip far = Y := by
  have a : Y.u = across p q ∨ Y.u = -across p q := by
    have r : Slide.Axes Y.v Y.u :=
      ⟨Y.axes.second,Y.axes.first,by
        rw [show dot2 Y.v Y.u = dot2 Y.u Y.v by simp [dot2]; ring]; exact Y.axes.perp⟩
    have b : Lock.perp (shaft p q) = across p q := by
      ext <;> simp [Lock.perp,across,shaft,Trunk.transverse,realPt]
    have k : Lock.perp (-shaft p q) = -across p q := by
      rw [← b]
      ext <;> simp [Lock.perp]
    have u := Lock.signs r
    rw [h] at u
    cases far
    · simpa [hand,k,or_comm] using u
    simpa [hand,b] using u
  rcases a with a|a
  · exact ⟨false,pose_eq o.symm a.symm h.symm⟩
  exact ⟨true,pose_eq o.symm a.symm h.symm⟩

theorem aligned (e : step p q) (T : Pose) (o : T.org = 0) (j : Option Bool)
    (h : realPt (q-p) = ray T j) :
    ∃ flip, view e flip false = transform T j := by
  apply sense
  · cases j
    · exact o
    rfl
  rw [shaft,h]
  rcases j with _|(_|_) <;> simp [transform,frame,ray,hand]

end Tines
end VertexDecision.Universal.Fabric

