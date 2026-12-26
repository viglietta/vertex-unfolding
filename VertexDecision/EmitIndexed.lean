import VertexDecision.EmitUpper

namespace VertexDecision
open Flare ETR Emitter

structure Indexed (f v : ℕ) where
  root : Fin f
  seed : Fin v
  row : Fin f → List (Fin v)
  coord : Fin v → Point

variable {f v l m : ℕ} {P : Instance} {u : Indexed f v}

def Indexed.input (u : Indexed f v) : Input (Fin f) (Fin v) :=
  ⟨List.finRange f,u.row,u.coord,u.root,u.seed⟩

def Indexed.output (u : Indexed f v) := u.input.generate

structure Instance.Presents (P : Instance) (u : Indexed f v) where
  face : Fin f ≃ P.F
  node : Fin v ≃ P.N
  coord : ∀ i, u.coord i = P.coord (node i)
  uses : ∀ i j, j ∈ u.row i ↔ P.uses (face i) (node j)
  length : ∀ i, (u.row i).length = Flags.mass (P.uses (face i))

theorem Instance.Listing.index (a : Listing P) (z : P.N) :
    ∃ t : Indexed (Fintype.card P.F) (Fintype.card P.N), Nonempty (P.Presents t) := by
  let i := Fintype.equivFin P.F
  let j := Fintype.equivFin P.N
  let t : Indexed (Fintype.card P.F) (Fintype.card P.N) :=
    ⟨i a.root,j z,fun f => (a.row (i.symm f)).map j,P.coord ∘ j.symm⟩
  refine ⟨t,⟨⟨i.symm,j.symm,fun _ => rfl,?_,?_⟩⟩⟩
  · intro f v
    change v ∈ (a.row (i.symm f)).map j ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨x,h,rfl⟩
      simpa using (a.members _ _).mp h
    · intro h
      exact ⟨j.symm v,(a.members _ _).mpr h,j.apply_symm_apply _⟩
  · intro f
    exact (List.length_map j).trans (a.arity _)

theorem Instance.valid.indexed (h : P.valid) :
    ∃ t : Indexed (Fintype.card P.F) (Fintype.card P.N), Nonempty (P.Presents t) := by
  obtain ⟨a⟩ := h.listed
  obtain ⟨z,_⟩ := h.occupied a.root
  exact a.index z

namespace Instance.Presents

theorem identifies (e : P.Presents u) (i : Fin f) :
    FaceOn (spatial ∘ P.coord) P.uses (e.face i) =
      FaceOn (spatial ∘ u.input.coord) (ETR.uses u.input.row) i := by
  ext x
  constructor
  · rintro ⟨j,h,rfl⟩
    refine ⟨e.node.symm j,(e.uses _ _).mpr (by simpa using h),?_⟩
    simp [Indexed.input,e.coord]
  · rintro ⟨j,h,rfl⟩
    exact ⟨e.node j,(e.uses _ _).mp h,by simp [Indexed.input,e.coord]⟩

theorem iff (e : P.Presents u) (h : P.valid) :
    (∃ w, u.output.1.eval w) ↔ P.unfolds := by
  have distinct : Function.Injective (spatial ∘ u.input.coord) := by
    intro i j eq
    apply e.node.injective
    apply h.distinct
    simpa only [Function.comp_apply,Indexed.input,e.coord] using eq
  unfold Indexed.output
  rw [u.input.correct (by simp [Indexed.input]) distinct]
  constructor
  · rintro ⟨d,hd⟩
    exact Branches.transfer e.face.symm (fun i => by rw [← e.identifies,Equiv.apply_symm_apply]) d hd
  · rintro ⟨d,hd⟩
    exact Branches.transfer e.face e.identifies d hd

theorem cost (e : P.Presents u) (c : CoordBound P.coord l)
    (a : ∀ i, Flags.mass (P.uses i) ≤ m) :
    Bounded l (operations f m) u.output := by
  have length : u.input.faces.length = f := by simp [Indexed.input]
  have bound : CoordBound u.input.coord l := by
    intro i
    simp only [Indexed.input,e.coord]
    exact c _
  have est := u.input.cost bound (fun i => (e.length i).trans_le (a _))
  rw [length] at est
  exact est

theorem upper (e : P.Presents u) (h : P.restricted) (c : CoordBound P.coord l) :
    u.output.1.quadratic (l+1) ∧ u.output.1.size ≤ u.output.2 ∧
      u.output.2 ≤ 14190*f^2 + 46135*f + 3 ∧ ((∃ w, u.output.1.eval w) ↔ P.unfolds) := by
  have b := e.cost c h.2.1
  rw [restricted_cost] at b
  exact ⟨b.1,b.2.1,b.2.2,e.iff h.1⟩

end Instance.Presents

end VertexDecision
