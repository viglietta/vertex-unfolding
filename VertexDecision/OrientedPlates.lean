import VertexDecision.OrientedPlateMaps

noncomputable section
namespace VertexDecision
open Flare Lock Lock.Plate VertexDecision.Array
open scoped Classical

namespace Trace.Build
open OrientedPlate

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ}

namespace Design
variable (D : Design Q s)

private theorem mobile (d : Descriptor) (o p b t v : V2) :
    Similarity (fun x => match d with
      | .link => o + path p b x
      | .plank _ => t + footpath v x
      | _ => t + hat v x) := by
  cases d
  · exact (similarity_hat v).shift t
  · exact (similarity_hat v).shift t
  · exact ((similarity_footpath (b-p)).shift p).shift o
  · exact (similarity_footpath v).shift t
  · exact (similarity_hat v).shift t

theorem draw_similarity (u : Main Q) : Similarity (D.draw u) := by
  have p (v : Main Q) : Similarity (D.post v) :=
    (similarity_post (posts Q v)).shift (D.pos (home Q v))
  rcases u with g|⟨q,i⟩
  · exact p (.inl g)
  by_cases h : (Branch.enter i).isSide = true
  · change Similarity (fun x => D.draw (.inr ⟨q,i⟩) x)
    simp only [draw,ite_eq_left h]
    exact p _
  change Similarity (fun x => D.draw (.inr ⟨q,i⟩) x)
  simp only [draw,ite_eq_right h]
  exact mobile (describe Q (s^4) (.inr ⟨q,i⟩)) _ _ _ _ _

def direct : Main Q ⊕ Tags (describe Q (s^4)) → V2 → V2
  | .inl u => D.draw u
  | .inr t => D.assembly (.inr t) ∘ reindex t.val.2.2

theorem direct_similarity (u : Main Q ⊕ Tags (describe Q (s^4))) :
    Similarity (D.direct u) := by
  rcases u with g|t
  · exact D.draw_similarity g
  exact (similarity_physical (D.midpoint t.val.1 t.val.2.1)
    ((posts Q t.val.1).frame t.val.2.1)).compose (similarity_tag s t.val.2.2)

theorem direct_image (u : Main Q ⊕ Tags (describe Q (s^4))) :
    D.direct u '' Lock.Plate.corners (sheet (describe Q (s^4)) s u) =
    D.assembly u '' Lock.Plate.corners (sheet (describe Q (s^4)) s u) := by
  rcases u with g|t
  · rfl
  change (D.assembly (.inr t) ∘ reindex t.val.2.2) '' Lock.Plate.corners (tagList s) =
    D.assembly (.inr t) '' Lock.Plate.corners (tagList s)
  rw [tag_set,Set.image_comp,reindex_image]

theorem direct_installed :
    Installed (describe Q (s^4)) s (graph Q) (socket Q) D.direct := by
  obtain ⟨a,b,c,d⟩ := D.installed
  refine ⟨?_,?_,c,?_⟩
  · rintro (g|t) x hx y hy
    · exact a (.inl g) x hx y hy
    have k (v : V2) (h : v ∈ Lock.Plate.corners (sheet (describe Q (s^4)) s (.inr t))) :
        reindex t.val.2.2 v ∈ Lock.Plate.corners (sheet (describe Q (s^4)) s (.inr t)) := by
      change v ∈ Lock.Plate.corners (tagList s) at h
      change _ ∈ Lock.Plate.corners (tagList s)
      rw [tag_set] at h ⊢
      exact reindex_mem _ _ h
    have e : sq2 (reindex t.val.2.2 x - reindex t.val.2.2 y) = sq2 (x-y) := by
      generalize t.val.2.2 = w
      cases w <;> simp [reindex,sq2,dot2]
      ring
    exact (a (.inr t) _ (k x hx) _ (k y hy)).trans (congrArg (_ * ·) e)
  · intro u v ne
    rw [D.direct_image,D.direct_image]
    exact b u v ne
  · intro t
    rw [direct,direct,Function.comp_apply,reindex_zero]
    exact d t

theorem direct_exposed (h : Tiny s) :
    (machine Q h).Exposed (westAnchor Q h) D.direct := by
  rintro ⟨u,x,hx⟩
  have e := (Set.ext_iff.mp (D.direct_image u) (D.direct u x)).mp ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq⟩ := e
  exact (D.assembly_min u y hy).trans_eq (congrArg Prod.fst eq)

end Design

theorem factor_positive {U : Type} (d : U → Descriptor) (h : Tiny s) (u : U ⊕ Tags d) :
    0 < factor d s u := by
  have hs := h.1
  rcases u with v|t
  · change 0 < (d v).factor s
    cases d v <;> simp only [Descriptor.factor] <;> positivity
  · change 0 < tagFactor s
    unfold tagFactor
    positivity

end Trace.Build

namespace Kit
open Trace.Build.OrientedPlate

variable {U K : Type} (A : Kit U K)
    {f : U → V2 → V2}

def Direct (f : U → V2 → V2) :=
  ∀ u, 0 < A.scale u ∧ ∀ x y z,
    Cell.turn (f u x) (f u y) (f u z) = A.scale u * Cell.turn x y z

theorem direct_of_similarity (p : A.Placed f) (pos : ∀ u, 0 < A.scale u)
    (d : ∀ u, Similarity (f u)) : A.Direct f := by
  intro u
  refine ⟨pos u,?_⟩
  obtain ⟨k,a,b⟩ := d u
  obtain ⟨x,hx,_⟩ := (A.ring u).rich 0 0
  obtain ⟨y,hy,ne,_⟩ := (A.ring u).rich x x
  have nz : sq2 (y-x) ≠ 0 := by
    intro hz
    apply ne
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at hz
    apply Prod.ext
    · nlinarith [sq_nonneg (y.2-x.2)]
    · nlinarith [sq_nonneg (y.1-x.1)]
  have e : k = A.scale u :=
    mul_right_cancel₀ nz ((a y x).symm.trans (p.1 u y hy x hx))
  rw [← e]
  exact b

theorem Direct.positive {A : Kit U K} (h : A.Direct f) (u : U) {x y z : V2}
    (t : 0 < Cell.turn x y z) : 0 < Cell.turn (f u x) (f u y) (f u z) := by
  rw [(h u).2]
  exact mul_pos (h u).1 t

variable [Fintype U] [Fintype K] [Nonempty U]

theorem direct_rows (d : A.Direct f) :
    A.pins.ConvexRows (fun x => f x.1 x.2.val) := by
  rintro ⟨u,x⟩ ⟨v,y⟩ e a b
  change u = v at e
  subst v
  have m : y.val ≠ x.val := fun k => a (congrArg (Sigma.mk u) (Subtype.ext k))
  have n : y.val ≠ ((A.ring u).next x).val :=
    fun k => b (congrArg (Sigma.mk u) (Subtype.ext k))
  exact d.positive u (((((A.ring u).goes x).2.2 y.val y.property).resolve_left m).resolve_left n)

end Kit

namespace Trace.Build

theorem oriented_plates {n m : ℕ} (Q : Fin m → Equation (Fin n)) {s : ℝ}
    (h : Tiny s) (sat : Satisfiable Q) :
    let A := machine Q h
    ∃ f, A.Placed f ∧ A.Exposed (westAnchor Q h) f ∧ A.Direct f ∧
        A.pins.ConvexRows (fun x => f x.1 x.2.val) := by
  intro A
  obtain ⟨D⟩ := design h sat
  let G := skeleton Q (Scale.fourth h.1 h.sm)
  have p : A.Placed D.direct := (G.installed h _).mpr D.direct_installed
  have d : A.Direct D.direct :=
    A.direct_of_similarity p (factor_positive (describe Q (s^4)) h) D.direct_similarity
  exact ⟨D.direct,p,D.direct_exposed h,d,A.direct_rows d⟩

end Trace.Build
end VertexDecision
