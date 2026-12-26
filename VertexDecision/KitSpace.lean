import VertexDecision.Kit

noncomputable section
namespace VertexDecision
open Flare Tilt Cap Lock.Plate
open scoped Classical

structure PatternFit (xs : List V2) (s w : ℝ) (b : V2 → ℝ) (f : V2 → P2) : Prop where
  lengths : ∀ x ∈ Lock.Plate.corners xs, ∀ y ∈ Lock.Plate.corners xs,
    sq2 (real2 (f x) - real2 (f y)) = s * sq2 (x-y)
  width : 0 < w ∧ ExceedsWidth ((real2 ∘ f) '' Lock.Plate.corners xs) w
  direct : ∀ x ∈ Lock.Plate.corners xs, ∀ y ∈ Lock.Plate.corners xs,
    ∀ z ∈ Lock.Plate.corners xs, 0 < Cell.turn x y z →
      0 < Cell.turn (real2 (f x)) (real2 (f y)) (real2 (f z))
  span : ∀ x ∈ Lock.Plate.corners xs, ∀ y ∈ Lock.Plate.corners xs,
    StrictSide (Lock.Plate.corners xs) x y →
    |(real2 (f x)).1-(real2 (f y)).1| < min (b x) (b y)

namespace Kit
variable {U K : Type} (A : Kit U K) (w : U → ℝ) (b : U → V2 → ℝ)

structure Budgets : Prop where
  own : ∀ u, ∀ x ∈ Lock.Plate.corners (A.list u), b u x ≤ w u
  left : ∀ k, b (A.graph.left k) (A.joint (.inl k)) ≤ w (A.graph.right k)
  right : ∀ k, b (A.graph.right k) (A.joint (.inr k)) ≤ w (A.graph.left k)

def place (A : Kit U K) (f : U → V2 → P2) (x : A.Flag) := f x.1 x.2.val

variable [Fintype U] [Fintype K] [Nonempty U]
variable (P : A.pins.Ancestry) (f : U → V2 → P2)

def Ahead := ∀ u, u ≠ P.root → ∀ x ∈ Lock.Plate.corners (A.list u),
  x ≠ (P.entry u).2.val →
    (real2 (f u (P.entry u).2.val)).1 < (real2 (f u x)).1

theorem allowance (h : A.Budgets w b) (x : A.Flag) (u : U)
    (e : A.pins.plates.uses u (A.pins.point x)) : b x.1 x.2.val ≤ w u := by
  obtain ⟨y,hy,g⟩ := e
  change y.1 = u at hy
  subst u
  by_cases a : x = y
  · subst y
    exact h.own _ _ x.2.property
  obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := A.pins.pair _ _ a g.symm
  · exact h.left k
  · exact h.right k

theorem forward (a : A.Ahead P f) : P.Forward (real2 ∘ A.place f) := by
  intro u ne x hx d
  have k := P.host u
  generalize i : P.entry u = y at *
  obtain ⟨v,r⟩ := x
  obtain ⟨t,q⟩ := y
  change t = u at k
  change v = u at hx
  subst t v
  have t := a u ne _ r.property
  rw [i] at t
  exact t (fun e => d (congrArg (Sigma.mk u) (Subtype.ext e)))

theorem prototype (h : A.Budgets w b) (a : A.Ahead P f)
    (t : ∀ u, PatternFit (A.list u) (A.scale u) (w u) (b u) (f u)) :
    A.Scaled (real2 ∘ A.place f) ∧ Pins.Prototype P (A.place f) w := by
  refine ⟨fun u x y => (t u).lengths _ x.property _ y.property,
    ⟨?_,A.forward P f a,?_,?_⟩⟩
  · rintro ⟨u,x⟩ ⟨v,y⟩ e ne next
    change u = v at e
    subst v
    let z := (A.ring u).around x
    have m := (A.ring u).goes x
    have b : y.val ≠ x.val := fun g => ne (congrArg (Sigma.mk u) (Subtype.ext g))
    have c : y.val ≠ z.val := fun g => next (congrArg (Sigma.mk u) (Subtype.ext g))
    exact (t u).direct _ x.property _ z.property _ y.property
      (((m.2.2 y y.property).resolve_left b).resolve_left c)
  · intro u
    refine ⟨(t u).width.1,?_⟩
    have sub : (real2 ∘ f u) '' Lock.Plate.corners (A.list u) ⊆ A.pins.nominal (A.place f) u := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨u,x,hx⟩,rfl,rfl⟩
    intro n hn
    obtain ⟨x,hx,y,hy,g⟩ := (t u).width.2 n hn
    exact ⟨x,sub hx,y,sub hy,g⟩
  · rintro ⟨u,x⟩ v e
    let z := (A.ring u).around x
    have g := (t u).span _ x.property _ z.property ((A.ring u).goes x).2.2
    rcases e with r|r
    · exact ((lt_min_iff.mp g).1).trans_le (A.allowance w b h ⟨u,x⟩ v r)
    · exact ((lt_min_iff.mp g).2).trans_le (A.allowance w b h ⟨u,z⟩ v r)

theorem sides (u : U) : Flags.mass (A.pins.plates.uses u) ≤ (A.list u).length := by
  let g : Lock.Plate.Corner (A.list u) → {x // A.pins.plates.uses u x} :=
    fun x => ⟨A.pins.point ⟨u,x⟩,⟨⟨u,x⟩,rfl,rfl⟩⟩
  have onto : Function.Surjective g := by
    rintro ⟨y,⟨v,x⟩,e,rfl⟩
    change v = u at e
    subst v
    exact ⟨x,rfl⟩
  exact (Fintype.card_le_of_surjective g onto).trans (corner_bound _)

end Kit
end VertexDecision
