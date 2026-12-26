import VertexDecision.GridPeak

namespace VertexDecision.Cap.Patch.Select
open Flare

variable {n m l : ℕ} {a b : ℚ} {p : Script} {u : Cut}

theorem lerp_size (x : SmallRat n (a:ℝ)) (y : SmallRat m (b:ℝ))
    (c : SmallRat l u.depth.val) :
    SmallRat (n+m+2*l+2) (lerp a b u:ℝ) := by
  rw [lerp_cast]
  exact ((((SmallRat.one 0).sub c).mul x).add (c.mul y)).mono (by omega)

theorem candidate_size (x : SmallRat n (a:ℝ)) (y : SmallRat m (b:ℝ))
    (xs : List ℚ) (i : Fin (xs.length+1)) :
    SmallRat (n+m+2*(xs.length+2)+2) (lerp a b ⟨_,i⟩:ℝ) :=
  lerp_size x y (testDepth_cost i)

structure Input.Fits (n : ℕ) (f : Input) : Prop where
  a : SmallRat n (f.a:ℝ)
  b : SmallRat n (f.b:ℝ)
  c : SmallRat n (f.c:ℝ)

variable {f : Input} (g : f.Fits n) (k : Profile.Cost m p.read)
include g k

theorem Input.Fits.d : SmallRat (3*n+4*m+4) (f.d p:ℝ) :=
  (lerp_size (u:=p.toward) (lerp_size (u:=p.side) g.a g.b k.side) g.c k.toward).mono (by omega)

theorem Input.Fits.left : SmallRat (4*n+6*m+6) (f.u p:ℝ) :=
  (lerp_size (u:=p.u) (g.d k) g.a k.u).mono (by omega)

theorem Input.Fits.v : SmallRat (4*n+6*m+6) (f.v p:ℝ) :=
  (lerp_size (u:=p.v) (g.d k) g.b k.v).mono (by omega)

theorem Input.Fits.w : SmallRat (4*n+6*m+6) (f.w p:ℝ) := by
  unfold Input.w
  split
  · exact (g.d k).mono (by omega)
  exact (lerp_size (u:=p.w) (g.d k) g.c k.w).mono (by omega)

theorem Input.Fits.z : SmallRat (5*n+8*m+8) (f.z p:ℝ) := by
  unfold Input.z
  split
  · exact (g.d k).mono (by omega)
  exact (lerp_size (u:=p.z) (g.w k) g.c k.z).mono (by omega)

theorem Input.Fits.mark (i : Row) : SmallRat (8*n+14*m+14) (f.mark p i:ℝ) := by
  rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i with rfl|rfl|rfl|rfl|rfl
  · exact (lerp_size (u:=p.x) (g.w k) (g.left k) k.x).mono (by omega)
  · exact (g.left k).mono (by omega)
  · exact (g.z k).mono (by omega)
  · exact (g.v k).mono (by omega)
  exact (lerp_size (u:=p.y) (g.w k) (g.v k) k.y).mono (by omega)

omit g k

theorem discarded_size {I : Type} [DecidableEq I] (F : I → Input) (S : List ℚ)
    (fits : ∀ i, (F i).Fits n) (spread : ∀ i, (F i).spread)
    (small : ∀ t ∈ S, SmallRat n (t:ℝ)) (steps : List I) :
    ∀ y ∈ banned F S steps (batch F S steps),
      SmallRat (8*n+14*(S.length+5*steps.length+6)+14) (y:ℝ) := by
  intro y h
  rcases List.mem_append.mp h with old|new
  · exact (small _ old).mono (by omega)
  obtain ⟨i,e,w⟩ := List.mem_flatMap.mp new
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp w
  exact (fits i).mark (p:=batch F S steps i) ((batch_partial F S spread steps).1 i e).1 j

end VertexDecision.Cap.Patch.Select
