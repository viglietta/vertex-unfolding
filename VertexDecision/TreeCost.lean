import VertexDecision.TemplateCatalog
import VertexDecision.BoardCost

noncomputable section
namespace VertexDecision
open Flare Cap Tilt
open scoped Classical

namespace Cap.Pins
variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    (A : Pins U K R)

structure PricedData (task : Prop) (n : ℕ) (C M : R → P2) (F : U → P2) (w : U → ℝ) : Prop where
  size : ∀ u, Flags.mass (A.plates.uses u) ≤ 18
  original : ∀ i, SmallRat2 n (real2 (C i))
  rotated : ∀ i, SmallRat2 n (real2 (M i))
  width : ∀ u, SmallRat n (w u)
  normal : ∀ u, SmallRat2 (frameBits n (Fintype.card R) (Fintype.card U)) (real2 (F u))
  upright : A.UprightFamily (A.view M F) (A.solid M F) scale w
  wide : ∀ u, ExceedsWidth (A.nominal M u) (w u)
  same : ∀ d, A.congruent (real2 ∘ C) (A.solid M F d)
  extract : A.Paper (real2 ∘ C) → task
  provide : task → A.Western (real2 ∘ C) (A.radius (real2 ∘ C))

def Priced (task : Prop) (n : ℕ) := ∃ C M F w, A.PricedData task n C M F w

variable {A} {task : Prop} {n : ℕ} {C M : R → P2} {F : U → P2} {w : U → ℝ}

theorem Priced.prepared (h : A.Priced task n) : A.Prepared task 18 := by
  obtain ⟨_,_,_,_,t⟩ := h
  exact ⟨t.size,_,_,_,_,_,t.upright,t.same,A.radius_one _,t.extract,t.provide⟩

def treeBits (n r u e d : ℕ) := placeBits d (frameBits n r u) n e

theorem PricedData.position (h : A.PricedData task n C M F w)
    {d : ℝ} {l : ℕ} (small : SmallRat l d) (x : A.Bottom) :
    let b := treeBits n (Fintype.card R) (Fintype.card U) (Fintype.card K) l
    SmallRat2 b (A.view M F d x) ∧ SmallRat3 b (A.solid M F d x) :=
  A.position_cost small h.normal h.rotated x

theorem PricedData.radius (h : A.PricedData task n C M F w) :
    SmallRat (radiusBits n (Fintype.card R) (Fintype.card U)) (A.radius (real2 ∘ C)) :=
  A.radius_cost (p:=real2 ∘ C) h.original

theorem treeBits_mono {r r' u u' e e' : ℕ}
    (rle : r ≤ r') (ule : u ≤ u') (ele : e ≤ e') (d : ℕ) :
    treeBits n r u e d ≤ treeBits n r' u' e' d := by
  unfold treeBits placeBits layoutBits planBits frameBits
  gcongr

theorem PricedData.polynomial (h : A.PricedData task n C M F w)
    {b : ℕ} (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    {d : ℝ} {l : ℕ} (small : SmallRat l d) (x : A.Bottom) :
    let t := treeBits n (45*b) (4*b) (4*b) l
    SmallRat2 t (A.view M F d x) ∧ SmallRat3 t (A.solid M F d x) := by
  have := A.graph.tree_card (A.owner A.root) A.tree
  have a := treeBits_mono (n:=n) (r:=Fintype.card R) (r':=45*b) (u:=Fintype.card U)
    (u':=4*b) (e:=Fintype.card K) (e':=4*b) (by omega) (by omega) (by omega) l
  exact ⟨(h.position small x).1.mono a,(h.position small x).2.mono a⟩

end Cap.Pins

namespace Kit
variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U] (A : Kit U K)
    {C : A.Flag → P2} {P : A.pins.Ancestry} {w : U → ℝ}
    {n : ℕ} {q B : ℚ} {X : Finset P2} {W : Finset ℝ}

theorem prepare_cost (cfg : Pins.Catalog.Config X W n q B)
    (m : A.Scaled (real2 ∘ C)) (t : Pins.Prototype P C w)
    (corners : ∀ x, C x ∈ X) (width : ∀ u, w u ∈ W)
    (o : A.Flag) (p : ∀ i, A.pin i ≠ o) {task : Prop}
    (size : ∀ u, Flags.mass (A.pins.plates.uses u) ≤ 18)
    (yes : task → ∃ f, A.Placed f ∧ A.Exposed o f) (back : ∀ f, A.Placed f → task) :
    (A.pins.withRoot o p).Priced task n := by
  obtain ⟨Q,h⟩ := A.pins.changeRoot t o p
  obtain ⟨F,r,j,k⟩ := cfg.drawing h corners width
  refine ⟨C,Pins.spun C q,F,w,size,fun i => cfg.before _ (corners i),
    fun i => cfg.after _ (corners i),fun u => cfg.width _ (width u),r,j,
    fun u => (A.pins.withRoot o p).spin_width C w q u (h.width u).2,k,?_,?_⟩
  · rintro ⟨g,ha⟩
    obtain ⟨f,e⟩ := (A.print_iff m).mp ⟨g,ha.rigid,ha.apart,ha.pin⟩
    exact back f e
  · intro ok
    obtain ⟨f,d,e⟩ := yes ok
    exact A.western m o p f d e

end Kit

namespace Trace.Build
open VertexDecision.Array
variable {s : ℝ}

theorem priced_formula (h : Tiny s) (r : ScalarQ s) :
    ∃ n : ℕ, ∀ {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V),
      let Q := (Reduction.generate t).equations
      let A := machine Q h
      ∃ (o : A.Flag) (p : ∀ i, A.pin i ≠ o),
        (A.pins.withRoot o p).Priced (∃ x, t.eval x) n := by
  obtain ⟨n,q,B,cfg⟩ := Pins.Catalog.prepare (Library.points (s^4) s) (Library.widths s)
    (Library.width_exact r)
  refine ⟨n,?_⟩
  intro V _ _ t Q A
  let G := skeleton Q (Scale.fourth h.1 h.sm)
  obtain ⟨P,c,b,g,a⟩ := G.finite_layout h r (compatible Q (s^4))
    (board_rational Q (r.pow 4)) (Library.covers Q (s^4))
  obtain ⟨o,p,l⟩ := unpinned Q h
  refine ⟨o,p,A.prepare_cost cfg b g a (Library.width_inside G.kind s) o p (G.bounded h) ?_ ?_⟩
  · intro sat
    obtain ⟨f,y,z⟩ := l ((Reduction.equations_iff t).mp sat)
    exact ⟨f,(G.installed h f).mpr y,z⟩
  · intro f a
    exact (installed_real_iff t h).mp ⟨f,(G.installed h f).mp a⟩

def fixedS : ℝ := 1/1000000000

theorem fixed_tiny : Tiny fixedS := by norm_num [Tiny,fixedS]
theorem fixed_exact : ScalarQ fixedS := by unfold fixedS; scalar_closure

theorem first_stage :
    ∃ n : ℕ, ∀ {V : Type} [Fintype V] [RealSystem.Enumeration V]
      {l : ℕ} (t : ETR.Formula V), RealSystem.Circuit.bits l t →
      let Q := (Reduction.generate t).equations
      let A := machine Q fixed_tiny
      let b := budget (Fintype.card V) t.size l
      ∃ (o : A.Flag) (p : ∀ i, A.pin i ≠ o),
        (A.pins.withRoot o p).Priced (∃ x, t.eval x) n ∧
        Fintype.card (skeleton Q (Scale.fourth fixed_tiny.1 fixed_tiny.sm)).Panels + 3 ≤ 4*b ∧
        Fintype.card A.Flag + 27 ≤ 45*b := by
  obtain ⟨n,h⟩ := priced_formula fixed_tiny fixed_exact
  refine ⟨n,?_⟩
  intro V _ _ l t e Q A b
  obtain ⟨o,p,r⟩ := h t
  exact ⟨o,p,r,formula_count t e fixed_tiny⟩

end Trace.Build
end VertexDecision
