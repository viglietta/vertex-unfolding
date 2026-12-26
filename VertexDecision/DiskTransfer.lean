import VertexDecision.DiskRoots
import VertexDecision.Shell

noncomputable section
namespace VertexDecision.Branches
open Flare Relation Cap DiskSection
open scoped Classical

theorem face_injective {V F : Type} [Fintype V] [Fintype F]
    {pos : V → V3} {face : F → V3 → Prop} {inc : F → V → Prop} {adj : V → V → Prop}
    (h : PolyhedralSphere face pos inc adj) : Function.Injective face := by
  intro f g eq
  by_contra ne
  have share (x : V) (a : inc f x) : inc g x := by
    have a : face f (pos x) := h.corners ▸ (show FaceOn pos inc f (pos x) from ⟨x,a,rfl⟩)
    rw [eq,h.corners] at a
    obtain ⟨y,m,e⟩ := a
    exact (h.distinct e) ▸ m
  obtain ⟨x,a⟩ := h.occupied f
  obtain ⟨y,z,yz,b⟩ := h.twoSides x f a
  obtain ⟨xy,fy⟩ := (b y).mpr (.inl rfl)
  obtain ⟨xz,fz⟩ := (b z).mpr (.inr rfl)
  have n : x ≠ y := fun e => h.simple x (e.symm ▸ xy)
  rcases (h.shared f g x y ne n a fy (share x a) (share y fy)).2 z fz (share z fz) with u|u
  · exact h.simple x (u ▸ xz)
  · exact yz u.symm

theorem transfer {A B : Type} {f : A → V3 → Prop} {g : B → V3 → Prop}
    (e : A ≃ B) (eq : ∀ a, g (e a) = f a) (d : Development g) (h : d.connected) :
    ∃ c : Development f, c.connected := by
  have j : ∀ a b, d.retained (e a) (e b) →
      ∃ p, f a p ∧ f b p ∧ d.place (e a) p = d.place (e b) p := by
    intro a b t
    rw [← eq a,← eq b]
    exact d.contact _ _ t
  refine ⟨⟨d.place ∘ e,?_,?_,fun a b => d.retained (e a) (e b),j⟩,?_⟩
  · intro a x y
    rw [← eq a]
    exact d.rigid _ _ _
  · intro a b ne
    rw [← eq a,← eq b]
    exact d.apart _ _ (e.injective.ne ne)
  · intro a b
    change ReflTransGen (fun a b => d.retained (e a) (e b)) a b
    have path := ReflTransGen.lift (p := fun a b => d.retained (e a) (e b))
      e.symm (fun x y t => by simpa [Function.onFun] using t) _ _ (h (e a) (e b))
    simpa [Function.onFun] using path

theorem Family.transfer {A : Type} [Finite A] {f : A → V3 → Prop} {g : Family}
    (sizes : Nat.card g.I ≤ Nat.card A) (inj : Function.Injective f)
    (cover : ∀ a, g.owns (f a)) (dev : g.develops) : ∃ d : Development f, d.connected := by
  choose e labels using cover
  have one : Function.Injective e := by
    intro a b t
    apply inj
    rw [← labels a,← labels b,t]
  let _ := g.finite
  have onto := one.bijective_of_nat_card_le sizes
  obtain ⟨d,h⟩ := dev
  exact Branches.transfer (Equiv.ofBijective e onto) labels d h

abbrev Start (U : Type) := U ⊕ Bool

def initial {U E : Type} (w : Shell.Core U E → V3 → Prop) (s : E) : Start U → V3 → Prop
  | .inl u => w (.inl u)
  | .inr false => w Shell.firstWall
  | .inr true => w (Shell.filler s)

namespace Stock
variable {D E U : Type} (m : Stock D E)

def result (w : Shell.Core U E → V3 → Prop) (W : D → V3) :
    Shell.All U E D DiskMap.Panel → V3 → Prop
  | .inl f => w f
  | .inr (d,false,i) => m.side d i
  | .inr (d,true,i) => m.crown d i (W d)

variable {m}

theorem Full.transfer [Fintype D] [Fintype E] [Fintype U]
    {w : Shell.Core U E → V3 → Prop} {a : Family} {W : D → V3}
    (h : m.Full (initial w m.s) a W) (count : Fintype.card E + 1 = Fintype.card D)
    (walls : ∀ e, e ≠ m.s → m.wall e = w (Shell.filler e))
    (inj : Function.Injective (m.result w W)) (dev : a.develops) :
    ∃ d : Development (m.result w W), d.connected := by
  apply Family.transfer _ inj _ dev
  · have sizes := h.2.2.2.2
    rw [Nat.card_eq_fintype_card (α := Start U),Nat.card_eq_fintype_card (α := D)] at sizes
    simp only [Start,Fintype.card_sum,Fintype.card_bool] at sizes
    rw [Nat.card_eq_fintype_card (α := Shell.All U E D DiskMap.Panel)]
    simp only [Shell.All,Face,Shell.Core,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
      DiskMap.count.1]
    omega
  · rintro ((u|(_|e))|⟨d,j,i⟩)
    · exact h.2.2.2.1 (.inl u)
    · exact h.2.2.2.1 (.inr false)
    · by_cases t : e = m.s
      · subst e
        exact h.2.2.2.1 (.inr true)
      · change a.owns (w (Shell.filler e))
        rw [← walls e t]
        exact h.2.2.1 e t
    · cases j
      · exact (h.2.1 d i).1
      · exact (h.2.1 d i).2

end Stock
end VertexDecision.Branches
