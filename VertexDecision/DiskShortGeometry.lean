import VertexDecision.DiskShortAdj
import VertexDecision.DiskShortInstall
import VertexDecision.DiskShortGlobalIndexed

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare Flare.Sections
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

variable {V T P B U : Type} {r : T} {L : Outline V T P} {special : P}
    (sel : Nonroot r → Fin 3) {order : Ordinary P sel → Bool}
    [Fintype P] [Fintype T] {C : Walls.Base L.perm B U}
    {count : Fintype.card T + 2 = Fintype.card (Option P)}

local notation "D" => UnitDisk P sel

variable {sel}
variable {p : CoreV V P B sel → V3} {b : Batch (UnitDisk P sel)} {g : UnitDisk P sel → Fin 3} {W : UnitDisk P sel → V3}
    {M q : ℝ} {rank : UnitDisk P sel → ℝ}

local notation "WallsAt" => L.coreFace special sel order C count p
local notation "At" => shortened sel p b g W
local notation "U26" => L.shortUses special sel order b.sort C count g

local notation "E26" => L.shortEdge special sel order b.sort C count g

variable (core : L.CoreGeometry special sel order C count p)
variable (h : ShortBand.Global M q (L.coreFace special sel order C count p) (rimPos sel p) rank b g W)
include core h

theorem short_distinct : Function.Injective At := by
  have away (v : CoreV V P B sel) (d : D) (i : Option ShortBand.Index) :
      p v ≠ (ShortBand.profile b g d).pos (b.t d) (W d) (.inr i) := by
    intro eq
    obtain ⟨f,u⟩ := core.covered v
    obtain ⟨_,e⟩ := h.base_only f d (.inr i) ⟨v,u,eq⟩
    cases e
  rintro (v|⟨d,i⟩) (u|⟨e,j⟩) eq
  · exact congrArg Sum.inl (core.distinct eq)
  · exact (away v e j eq).elim
  · exact (away u d i eq.symm).elim
  have pair := h.injective (a₁:=(d,.inr i)) (a₂:=(e,.inr j)) eq
  exact congrArg Sum.inr (Prod.ext (Prod.mk.inj pair).1 (Sum.inr.inj (Prod.mk.inj pair).2))

theorem short_convex (f : ShortF U P sel) (x y : ShortV V P B sel)
    (ed : E26 x y) (a : U26 f x) (v : U26 f y) :
    ∃ l : Form, l.atPt (At x) = 0 ∧ l.atPt (At y) = 0 ∧
      ∀ z, U26 f z → z ≠ x → z ≠ y → 0 < l.atPt (At z) := by
  rcases f with f|⟨d,k⟩
  · cases x with
    | inr x => contradiction
    | inl x =>
      cases y with
      | inr y => contradiction
      | inl y =>
        obtain ⟨l,w,r,s⟩ := core.convex f x y
          ((L.short_edge_core special sel order b.sort C count g x y).mp ed) a v
        refine ⟨l,w,r,?_⟩
        rintro (z|z) u ne neq
        · exact s z u (fun e => ne (congrArg Sum.inl e)) (fun e => neq (congrArg Sum.inl e))
        contradiction
  obtain ⟨i,m,rfl⟩ := a
  obtain ⟨j,n,rfl⟩ := v
  have cut := (L.short_edge_local special sel order b.sort C count g d i j).mp ed
  obtain ⟨l,w,r,s⟩ := (ShortBand.profile b g d).convex (h.valid.positive d) (h.works d).high k i j cut m n
  rw [short_local h,short_local h]
  refine ⟨l,w,r,?_⟩
  rintro _ ⟨z,u,rfl⟩ ne neq
  rw [short_local h]
  exact s z u (fun e => ne (congrArg (shortPoint sel b.sort d) e))
    (fun e => neq (congrArg (shortPoint sel b.sort d) e))

theorem short_proper (f j : ShortF U P sel) (x : V3) :
    Hull (FaceOn At U26 f) x ∧ Hull (FaceOn At U26 j) x ↔
      Hull (fun y => FaceOn At U26 f y ∧ FaceOn At U26 j y) x := by
  rw [short_faces h]
  exact h.proper core.proper f j x

theorem short_nonflat (f j : ShortF U P sel) (x y : ShortV V P B sel)
    (fj : f ≠ j) (ne : x ≠ y)
    (fx : U26 f x) (fy : U26 f y) (jx : U26 j x) (jy : U26 j y) :
    Across (FaceOn At U26 f) (FaceOn At U26 j) ∨ Across (FaceOn At U26 j) (FaceOn At U26 f) := by
  have atCorner (a : ShortF U P sel) (v : ShortV V P B sel) (m : U26 a v) :
      ShortBand.faces b g W WallsAt a (At v) := by
    rw [← short_faces h]
    exact ⟨v,m,rfl⟩
  rw [short_faces h]
  exact h.nonflat core.nonflat f j _ _ fj ((short_distinct core h).ne ne)
    (atCorner _ _ fx) (atCorner _ _ fy) (atCorner _ _ jx) (atCorner _ _ jy)

end VertexDecision.Cap.Outline
