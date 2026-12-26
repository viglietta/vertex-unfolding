import VertexDecision.Annulus
import VertexDecision.LowApprox

noncomputable section
namespace VertexDecision
open Flare Plane Filter _root_.Topology
namespace Cell

variable {I : Type} {F : Filter I} {a b c x : I → V2} {A B C X : V2}

theorem turn_limit (u : Tendsto a F (𝓝 A)) (v : Tendsto b F (𝓝 B)) (w : Tendsto c F (𝓝 C)) :
    Tendsto (fun i => turn (a i) (b i) (c i)) F (𝓝 (turn A B C)) :=
  (((v.sub u).fst_nhds.mul (w.sub u).snd_nhds).sub
    ((v.sub u).snd_nhds.mul (w.sub u).fst_nhds))

theorem dot_limit (u : Tendsto a F (𝓝 A)) (v : Tendsto b F (𝓝 B)) :
    Tendsto (fun i => dot2 (a i) (b i)) F (𝓝 (dot2 A B)) :=
  (u.fst_nhds.mul v.fst_nhds).add (u.snd_nhds.mul v.snd_nhds)

theorem Faces.persist (g : Faces A B X) (u : Tendsto a F (𝓝 A)) (v : Tendsto b F (𝓝 B))
    (w : Tendsto x F (𝓝 X)) : ∀ᶠ i in F, Faces (a i) (b i) (x i) :=
  ((turn_limit w u v).eventually (lt_mem_nhds g.1)).and
    (((dot_limit (v.sub u) (w.sub u)).eventually (lt_mem_nhds g.2.1)).and
      ((dot_limit (u.sub v) (w.sub v)).eventually (lt_mem_nhds g.2.2)))

theorem Balanced.persist (g : Balanced A B C X) (u : Tendsto a F (𝓝 A))
    (v : Tendsto b F (𝓝 B)) (w : Tendsto c F (𝓝 C)) (t : Tendsto x F (𝓝 X)) :
    ∀ᶠ i in F, Balanced (a i) (b i) (c i) (x i) :=
  (g.1.persist u v t).and ((g.2.1.persist v w t).and (g.2.2.persist w u t))

end Cell

namespace Cap.Outline

variable {V T P I : Type} {L : Outline V T P} {F : Filter I}
variable {low : V → V2} {u : Side T → V2}
variable {Y : I → V → V2} {U : I → Side T → V2}

theorem RingPlan.persist [Finite T] (r : L.RingPlan low u)
    (l : ∀ v, Tendsto (fun i => Y i v) F (𝓝 (low v)))
    (h : ∀ s, Tendsto (fun i => U i s) F (𝓝 (u s))) :
    ∀ᶠ i in F, L.RingPlan (Y i) (U i) := by
  have a : ∀ᶠ i in F, ∀ s, L.Central (Y i) s (U i s) :=
    eventually_all.mpr fun s => Cell.Balanced.persist (r.inner s) (l _) (l _) (l _) (h _)
  have b : ∀ᶠ i in F, ∀ s, 0 < Cell.turn (U i s) (U i (turn s)) (U i (prev s)) :=
    eventually_all.mpr fun s =>
      (Cell.turn_limit (h _) (h _) (h _)).eventually (lt_mem_nhds (r.inside s))
  have c : ∀ᶠ i in F, ∀ s, 0 < Cell.turn (L.atLow (Y i) s) (U i s) (U i (prev s)) :=
    eventually_all.mpr fun s =>
      (Cell.turn_limit (l _) (h _) (h _)).eventually (lt_mem_nhds (r.sector s))
  have d : ∀ᶠ i in F, ∀ s, 0 < Cell.turn (L.atLow (Y i) s) (U i s) (U i (turn s)) :=
    eventually_all.mpr fun s =>
      (Cell.turn_limit (l _) (h _) (h _)).eventually (lt_mem_nhds (r.away s))
  have e : ∀ᶠ i in F, ∀ s, 0 < Cell.turn (L.atLow (Y i) (prev s)) (U i s) (U i (turn s)) :=
    eventually_all.mpr fun s =>
      (Cell.turn_limit (l _) (h _) (h _)).eventually (lt_mem_nhds (r.endpos s))
  filter_upwards [a,b,c,d,e] with i q t z j k
  exact ⟨⟨q,t,z⟩,j,k⟩

theorem ring_rational [Fintype T] {J : Type} [Finite J] (o : L.Oriented low) (seen : J → ℝ) :
    ∃ U : Side T → V2, (∀ s, ScalarQ (U s).1 ∧ ScalarQ (U s).2) ∧
      Function.Injective (fun s => (U s).1) ∧ (∀ s j, (U s).1 ≠ seen j) ∧ L.RingPlan low U := by
  obtain ⟨u,_,_,none,g⟩ := ring_generic (K := ⊤) o (fun _ => ⟨trivial,trivial⟩) seen
  obtain ⟨Y,h,q,inj⟩ := Pins.rational_approx u
  have m : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ s j, (Y d s).1 ≠ seen j := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun j => ?_
    exact (h s).fst_nhds.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds (none s j))
  have f := g.persist (Y := fun _ => low) (fun _ => tendsto_const_nhds) h
  obtain ⟨d,p,_,a,b,c⟩ := Pins.positive_rat (inj.and (m.and f))
  exact ⟨Y d,q d p,a,b,c⟩

end Cap.Outline
end VertexDecision
