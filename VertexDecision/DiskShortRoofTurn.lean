import VertexDecision.DiskShortRoofGlue

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Profile.Path

variable {s : Path c t W o z} {D : ShortBand.Panel → Pt → V2}

def triple (c : Profile) (f : ShortBand.Panel) : Pt × Pt × Pt :=
  if f.1 then (tip,band (next f.2),band f.2)
  else (band f.2,band (next f.2),shoulder c f.2)

def sense (b : Bool) (x : ℝ) := if b then x < 0 else 0 < x

def facesUp (c : Profile) (D : ShortBand.Panel → Pt → V2) (b : Bool) :=
  ∀ f, let q := triple c f
    sense b (Cell.turn (D f q.1) (D f q.2.1) (D f q.2.2))

theorem flip_acts (b : Bool) (x y : V2) :
    sq2 (flip b x-flip b y) = sq2 (x-y) := by
  cases b <;> simp [sq2,dot2,flip]
  ring

theorem flip_up (b : Bool) {x y z : V2} (h : 0 < Cell.turn x y z) :
    sense b (Cell.turn (flip b x) (flip b y) (flip b z)) := by
  cases b
  · simpa [sense,flip]
  simp only [sense,ite_true]
  simp only [Cell.turn,flip,Plane.det,ite_true,Prod.fst_sub,Prod.snd_sub] at h ⊢
  linarith only [h]

theorem flip_hull (b : Bool) (S : Set V2) :
    convexHull ℝ (flip b '' S) = flip b '' convexHull ℝ S := by
  have lin : IsLinearMap ℝ (flip b) := by
    constructor
    · intro x y
      cases b <;> ext <;> simp [flip,add_comm]
    intro r x
    cases b <;> ext <;> simp [flip]
  exact (lin.image_convexHull S).symm

def rotate (R : V2 → V2) (b : Bool) (D : ShortBand.Panel → Pt → V2) :=
  fun f => R ∘ flip b ∘ D f

theorem changed (b : Bool) {R : V2 → V2} (r : preserve R) (f : ShortBand.Panel) :
    shape c (rotate R b D) f = R '' (flip b '' shape c D f) := by
  simp only [shape,StrictTree.corners,rotate,Set.image_comp,r.rigid.2.2.1,flip_hull]

theorem Stage.transport (h : Stage s D) (b : Bool) {R : V2 → V2} (r : preserve R) :
    StrictTree.Metric (c.pos t W) (has c.g) (rotate R b D) ∧
    facesUp c (rotate R b D) b ∧
    StrictTree.Exact (has c.g) (rotate R b D) (tree o) := by
  refine ⟨?_,?_,?_⟩
  · intro f x y hx hy
    simp only [rotate,Function.comp_apply,r.rigid.1,flip_acts]
    exact h.laid.metric _ _ _ hx hy
  · intro f
    simp only [rotate,Function.comp_apply,r.rigid.2.1]
    apply flip_up
    have a := h.turns f
    unfold Positive at a
    unfold triple
    split <;> split at a <;> first | exact a | contradiction
  intro i j ne
  have k := (h.laid.exact_tree i j ne)
  change (_ → ∃ a, Link _ _ _ _ a ∧ shape c (rotate R b D) i ∩ shape c (rotate R b D) j = _) ∧
    (_ → Disjoint (shape c (rotate R b D) i) (shape c (rotate R b D) j))
  rw [changed b r,changed b r]
  have one : Function.Injective (flip b) := Function.LeftInverse.injective (g:=flip b) (flip_back b)
  constructor
  · intro e
    obtain ⟨a,p,u⟩ := k.1 e
    refine ⟨a,⟨p.1,p.2.1,by simp [rotate,p.2.2]⟩,?_⟩
    rw [← Set.image_inter r.inj,← Set.image_inter one,shape,shape,u,Set.image_singleton,Set.image_singleton]
    rfl
  intro e
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,eq⟩
  have yx := one (r.inj eq)
  subst y
  exact Set.disjoint_left.mp (k.2 e) hx hy

end VertexDecision.DiskSection.ShortBand.Profile.Roof
