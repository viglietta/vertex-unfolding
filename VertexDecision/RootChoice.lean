import VertexDecision.TreeReduction
import VertexDecision.Travel

noncomputable section
namespace VertexDecision
open Flare Cap Tilt Filter
open scoped Classical

namespace Cap.Pins
variable {U K R : Type} (A : Pins U K R)

def withRoot (o : R) (p : ∀ i, A.pin i ≠ o) : Pins U K R :=
  { A with root := o, free := p }

theorem changeRoot {C : R → P2} {P : A.Ancestry} {w : U → ℝ}
    (t : Prototype P C w) (o : R) (p : ∀ i, A.pin i ≠ o) :
    ∃ Q : (A.withRoot o p).Ancestry, Prototype Q C w := by
  let Q : (A.withRoot o p).Ancestry :=
    ⟨P.root,P.depth,P.prev,P.entry,P.port,P.host,P.source,P.joint,P.before⟩
  exact ⟨Q,t.faces,t.incoming,t.width,t.span⟩

def Western (C : R → V2) (B : ℝ) :=
  ∃ g, A.Copy C g ∧ ∀ x, (g A.root).1 ≤ (g x).1 ∧
    |(g x).1-(g A.root).1| ≤ B ∧ |(g x).2-(g A.root).2| ≤ B

def Prepared [Fintype R] (task : Prop) (bound : ℕ) :=
  (∀ u, Flags.mass (A.plates.uses u) ≤ bound) ∧
  ∃ (w : U → ℝ) (C : R → V2) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3) (B : ℝ),
    A.UprightFamily X pos Tilt.scale w ∧ (∀ d, A.congruent C (pos d)) ∧
    1 ≤ B ∧ (A.Paper C → task) ∧ (task → A.Western C B)

end Cap.Pins

namespace Kit
variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U] (A : Kit U K)
    {C : A.Flag → P2} {P : A.pins.Ancestry} {w : U → ℝ}

def Exposed (o : A.Flag) (f : U → V2 → V2) :=
  ∀ x : A.Flag, (f o.1 o.2.val).1 ≤ (f x.1 x.2.val).1

theorem western (m : A.Scaled (real2 ∘ C)) (o : A.Flag) (p : ∀ i, A.pin i ≠ o)
    (f : U → V2 → V2) (placed : A.Placed f) (e : A.Exposed o f) :
    (A.pins.withRoot o p).Western (real2 ∘ C) (A.pins.radius (real2 ∘ C)) := by
  let g := fun x : A.Flag => f x.1 x.2.val
  obtain ⟨d,r,j⟩ := placed
  suffices h : (A.pins.withRoot o p).Copy (real2 ∘ C) g by
    refine ⟨g,h,fun x => ⟨e x,h.travel Prod.fst ?_ x,h.travel Prod.snd ?_ x⟩⟩
    · intro x y
      simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub]
      linarith [sq_nonneg (x.2-y.2)]
    · intro x y
      simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub]
      linarith [sq_nonneg (x.1-y.1)]
  refine ⟨?_,?_,j⟩
  · rintro ⟨u,x⟩ ⟨v,y⟩ k
    change u = v at k
    subst v
    exact (d u _ x.property _ y.property).trans (m u x y).symm
  · intro u v ne
    change Disjoint (_root_.interior (A.pins.printFace g u)) (_root_.interior (A.pins.printFace g v))
    have eq := A.mark (g := g) (f := f) (fun _ _ => rfl)
    rw [eq,eq]
    exact (separation_iff _ _).mpr (r u v ne)

theorem prepare (m : A.Scaled (real2 ∘ C)) (t : Pins.Prototype P C w)
    (o : A.Flag) (p : ∀ i, A.pin i ≠ o) {task : Prop} {n : ℕ}
    (size : ∀ u, Flags.mass (A.pins.plates.uses u) ≤ n)
    (yes : task → ∃ f, A.Placed f ∧ A.Exposed o f) (back : ∀ f, A.Placed f → task) :
    (A.pins.withRoot o p).Prepared task n := by
  obtain ⟨Q,h⟩ := A.pins.changeRoot t o p
  obtain ⟨a,b,j,k⟩ := h.space
  have r : (A.pins.withRoot o p).Paper (real2 ∘ C) → task := by
    rintro ⟨g,ha⟩
    obtain ⟨f,e⟩ := (A.print_iff m).mp ⟨g,ha.rigid,ha.apart,ha.pin⟩
    exact back f e
  refine ⟨size,_,_,_,_,_,j,k,A.pins.radius_one (real2 ∘ C),r,?_⟩
  intro ok
  obtain ⟨f,d,e⟩ := yes ok
  exact A.western m o p f d e

end Kit
end VertexDecision
