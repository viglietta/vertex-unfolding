import VertexDecision.OrientedPlates
import VertexDecision.Layout

noncomputable section
namespace VertexDecision
open Flare Cap Tilt
open scoped Classical

namespace Cap.Pins
variable {U K R : Type} (A : Pins U K R)

def OrientedWestern (C : R → V2) (B : ℝ) :=
  ∃ g, A.Copy C g ∧ A.ConvexRows g ∧ ∀ x, (g A.root).1 ≤ (g x).1 ∧
    |(g x).1-(g A.root).1| ≤ B ∧ |(g x).2-(g A.root).2| ≤ B

theorem OrientedWestern.forget {A : Pins U K R} {C : R → V2} {B : ℝ}
    (h : A.OrientedWestern C B) : A.Western C B := by
  obtain ⟨g,a,_,b⟩ := h
  exact ⟨g,a,b⟩

end Cap.Pins

namespace Kit
variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U] (A : Kit U K)
    {C : A.Flag → P2}

theorem oriented_western (m : A.Scaled (real2 ∘ C)) (o : A.Flag) (p : ∀ i, A.pin i ≠ o)
    (f : U → V2 → V2) (placed : A.Placed f) (e : A.Exposed o f) (a : A.Direct f) :
    (A.pins.withRoot o p).OrientedWestern (real2 ∘ C) (A.pins.radius (real2 ∘ C)) := by
  let g := fun x : A.Flag => f x.1 x.2.val
  obtain ⟨d,r,j⟩ := placed
  suffices h : (A.pins.withRoot o p).Copy (real2 ∘ C) g by
    refine ⟨g,h,A.direct_rows a,fun x => ⟨e x,h.travel Prod.fst ?_ x,h.travel Prod.snd ?_ x⟩⟩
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

end Kit

namespace Trace.Build
open VertexDecision.Array RealSystem
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 700000

namespace Skeleton
variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U] (G : Skeleton U K)
variable {s k : ℝ} (h : Tiny s) [DecidableEq G.Panels] [DecidableEq (G.kit h).Flag]

theorem chart_faces (r : ScalarQ s) (p : G.Proper) (a : ∀ u, (G.kind u).exact)
    (m : ∀ u, G.kind u ∈ Library.kinds k)
    (o : (G.kit h).Flag) {u : U} (start : o.1 = .inl u)
    (es : List G.Arm) (all : ∀ e, e ∈ es) (sig : Scan.Signs) (q B : ℚ) :
    let C := (G.chart h o es sig q B).1
    (G.kit h).Scaled (real2 ∘ C) ∧ (G.kit h).pins.ConvexRows (real2 ∘ C) := by
  let A := G.kit h
  obtain ⟨P,root,eq⟩ := Scan.rooted A.pins o es all
  have t : P.root = .inl u := Eq.trans root start
  obtain ⟨scaled,prot,_⟩ := G.punched_ok h r p a m P t
  have same : Scan.pathInfo A.pins o es =
      (fun x => (P.depth x,P.prev x,P.entry x,P.port x)) := funext fun x => (eq x).symm
  have root' : o.1 = P.root := root.symm
  unfold chart
  dsimp only
  rw [same,root']
  exact ⟨scaled,prot.faces⟩

end Skeleton

theorem oriented_layout_iff (d : Constants) {V : Type} [Fintype V] [Enumeration V]
    (t : ETR.Formula V) :
    let Q := (Reduction.generate t).equations
    ∀ e, let C := real2 ∘ (layout d Q e).1
         let A := boardPins Q
         A.ConvexRows C ∧ (A.OrientedWestern C (A.radius C) ↔ ∃ x, t.eval x) := by
  intro Q e C A
  let G := boards Q
  obtain ⟨m,rows⟩ := G.chart_faces fixed_tiny fixed_exact (compatible Q (fixedS^4))
    (board_rational Q (fixed_exact.pow 4)) (Library.covers Q (fixedS^4))
    (westAnchor Q fixed_tiny) (u:=.inl (westTile _)) rfl (Scan.order e) (Scan.order_all e)
    d.signs d.rotation d.spread
  refine ⟨rows,?_,?_⟩
  · rintro ⟨g,ha,_,_⟩
    obtain ⟨f,p⟩ := ((printKit Q).print_iff m).mp ⟨g,ha.rigid,ha.apart,ha.pin⟩
    exact (installed_real_iff t fixed_tiny).mp ⟨f,(G.installed fixed_tiny f).mp p⟩
  · intro sat
    obtain ⟨f,p,w,a,_⟩ := oriented_plates Q fixed_tiny ((Reduction.equations_iff t).mp sat)
    exact (printKit Q).oriented_western m (westAnchor Q fixed_tiny)
      (westAnchor_ok Q fixed_tiny).1 f p w a

end Trace.Build
end VertexDecision
