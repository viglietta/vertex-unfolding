import VertexDecision.TwinDivider
import VertexDecision.TwinReady
import VertexDecision.TwinScreen

noncomputable section
namespace VertexDecision.DiskSection
open Flare Separation
open scoped Classical

variable {D V F : Type} [Finite V] {uses : F → V → Prop}
  {p p' : V → V3} {M q : ℝ} {rank : D → ℝ} {s : Seeds} {n : ℕ}

omit [Finite V] in
theorem wall_range (u : V → V3) (a : F → V → Prop) (f : F) :
    {z | FaceOn u a f z} = Set.range (fun x : {x // a f x} => u x) := by
  ext z
  exact ⟨fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩,fun ⟨x,e⟩ => ⟨x,x.property,e⟩⟩

theorem Spacing.move {slot : D → Fin 3 → V}
    (g : Spacing M q (FaceOn p uses) (fun d i => p (slot d i)) rank)
    (v : ∀ x, Twin3 s n (p x) (p' x)) (m : SmallRat n M) (r : SmallRat n q)
    (cost : ∀ d, SmallRat n (rank d)) (e : Agrees s (1000*(8*n+12))) :
    Spacing M q (FaceOn p' uses) (fun d i => p' (slot d i)) rank := by
  have mp : 0 ≤ M := by linarith only [g.big]
  have qp : 0 ≤ q := by linarith only [g.many]
  refine ⟨g.big,g.many,g.index,g.order,?_,?_,?_⟩
  · intro d
    obtain ⟨a,h⟩ := g.mounted d
    exact move_ready m r mp qp (e.mono (by omega)) (fun i => v (slot d i)) h
  · intro f d
    have h := g.screens f d
    rw [wall_range] at h ⊢
    exact move_screen mp m (e.mono (by omega)) (fun x => v x) (fun i => v (slot d i)) h
  · intro d t h
    exact move_separated m r (cost d) mp qp (e.mono (by omega))
      (fun i => v (slot d i)) (fun i => v (slot t i)) (g.separate d t h)

end VertexDecision.DiskSection
