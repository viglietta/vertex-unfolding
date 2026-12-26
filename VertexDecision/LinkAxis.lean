import VertexDecision.TagAxis

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate
open scoped Classical

variable {s : ℝ} {x y u : V2}

theorem leads_flip {S : Set V2} (h : ∀ x ∈ S, x ≠ E → dot2 u x < dot2 u E) :
    Leads (-u) E S := by
  intro x a b
  have t := h x a b
  simp [dot2] at t ⊢
  linarith

theorem fits_flip {xs : List V2} {p w : ℝ} {k : V2 → ℝ} (a : Lens.Fits xs p w k u) :
    Lens.Fits xs p w k (-u) := by
  refine ⟨⟨a.1.1.neg,a.1.2.neg⟩,?_,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,?_⟩
  · simpa [sq2,dot2] using a.2.1
  · intro x hx y hy e
    have g := a.2.2.2.2.2 x hx y hy e
    rw [show dot2 (-u) x - dot2 (-u) y = -(dot2 u x - dot2 u y) by simp [dot2]; ring,
      abs_neg]
    exact g

def linkAxis (s : ℝ) : V2 := (s^2,s^2)

theorem ends_link (h : Tiny s) :
    Leads (linkAxis s) 0 (Descriptor.link.cornerSet s) ∧
    Leads (-(linkAxis s)) E (Descriptor.link.cornerSet s) := by
  have p := h.tolerance.2.2.1
  have a := h.tolerance.2.2.2
  have z := sq_pos_of_pos h.1
  have range (x : V2) (e : x ∈ Descriptor.link.cornerSet s) :
      x = 0 ∨ x = E ∨ 0 < x.1+x.2 ∧ x.1+x.2 < 1 := by
    simp only [Descriptor.cornerSet,Descriptor.outlineAt,Lock.Plate.corners,Set.mem_ofPred_eq,
      link,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact .inl rfl | exact .inr (.inl rfl) | apply Or.inr; apply Or.inr
    all_goals simp [next,lower,upper,perp,E]
    all_goals constructor <;> linarith
  have eq (x) : dot2 (linkAxis s) x = s^2*(x.1+x.2) := by simp [linkAxis,dot2,mul_add]
  constructor
  · intro x e n
    rw [eq,eq]
    apply mul_lt_mul_of_pos_left _ z
    rcases (range _ e).resolve_left n with rfl|t
    · norm_num [E]
    · simpa using t.1
  · apply leads_flip
    intro x e n
    rw [eq,eq]
    apply mul_lt_mul_of_pos_left _ z
    rcases range _ e with rfl|rfl|t
    · norm_num [E]
    · contradiction
    · simpa [E] using t.2

theorem fit_link (h : Tiny s) (q : ScalarQ s) :
    Lens.Fits (Descriptor.link.outlineAt s) (Descriptor.link.factor s)
      (Descriptor.link.widthAt s) (Descriptor.link.budget s) (linkAxis s) := by
  have p := h.1
  have t : 0 < linkSize s := by unfold linkSize; positivity
  have m : sq2 (linkAxis s) = 2*s^4 := by simp [linkAxis,sq2,dot2]; ring
  have g := link_strict_short h.tolerance.2.2.1 (h.tolerance.2.2.2.trans (by norm_num))
  refine ⟨?_,m,show 0 < 2*s^4 by positivity,⟨9/25,by norm_num,link_width _,?_⟩,t,?_⟩
  · unfold linkAxis
    scalar_closure
  · change (linkSize s)^2 ≤ 2*s^4*(9/25)^2
    unfold linkSize
    linarith [show 0 < s^4 by positivity]
  · intro x hx y hy e
    have c := (follow0 (Descriptor.ring h (d := .link) trivial) g hx hy e).2
    have z (x : V2) : Descriptor.link.budget s x = linkSize s := by
      simp [Descriptor.budget,Descriptor.large,Descriptor.widthAt,min_eq_left (size_order h).2.2.1]
    rw [z,z,min_self]
    apply Lens.projected _ c t
    rw [m]
    unfold linkSize
    linarith [show 0 < s^4 by positivity]

end VertexDecision.Trace.Build
