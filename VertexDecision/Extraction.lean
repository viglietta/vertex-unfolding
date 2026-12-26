import VertexDecision.ReadBar

noncomputable section
namespace VertexDecision.Trace.Build
open Flare VertexDecision.Array

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot}
  {t : VertexDecision.Array.Task}

namespace Scene
variable (A : Scene Q s (s^4))

theorem extra (tiny : Tiny s) (h : VertexDecision.Array.Task.choose Q z = some t) :
    operation A.F A.W s (s^4) t := by
  obtain ⟨request,rfl⟩ := VertexDecision.Array.Task.source h
  have u := requested request
  have a := VertexDecision.Array.Task.allowed request
  cases t with
  | unit j => exact A.unit tiny (legal Q request).1 h
  | diagonal i j =>
    change VertexDecision.Array.Task.choose Q (.diagonal i j) = _ at h
    apply A.incline tiny u rfl
    all_goals simp [VertexDecision.Array.Task.slot,code,h,pair]
  | sum i j =>
    change VertexDecision.Array.Task.choose Q (.upper i j) = _ at h
    apply A.incline tiny u rfl
    all_goals simp [VertexDecision.Array.Task.slot,code,h,pair]
  | bar i j b =>
    change VertexDecision.Array.Task.choose Q (.diagonal i j) = _ at h
    have ne : ¬ (i < n ∧ i = j) := fun v => (Nat.not_lt.mpr a.1) v.1
    have g : code Q (.diagonal i j) 0 = some (.bar b) := by simp [code,h,ne]
    exact ⟨_,_,A.bar_station tiny u g⟩

theorem equipped (tiny : Tiny s) : Equipped Q A.F A.W s (s^4) :=
  ⟨A.braced tiny,fun _ a _ b => A.link tiny a b,fun _ a _ b => A.half tiny a b,
    A.master tiny,fun _ _ _ h => A.extra tiny h⟩

include A in
theorem solve (tiny : Tiny s) : Satisfiable Q :=
  (A.equipped tiny).sound tiny (Scale.fourth tiny.1 tiny.sm)

end Scene

def installable (Q : Fin m → Equation (Fin n)) (s : ℝ) :=
  ∃ f, Installed (describe Q (s^4)) s (graph Q) (socket Q) f

theorem extract (tiny : Tiny s) (h : installable Q s) : Satisfiable Q := by
  obtain ⟨f,h⟩ := h
  let r := Scale.fourth tiny.1 tiny.sm
  obtain ⟨a⟩ := describe_scene (r := r) (Q := Q)
    (compress (S := skeleton Q r) (s := s) (F := f) h tiny.1 tiny.sm)
  exact a.solve tiny

theorem extract_real {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V)
    (tiny : Tiny s) (h : installable (Reduction.generate t).equations s) : ∃ x, t.eval x :=
  (Reduction.equations_iff t).mpr (extract tiny h)

end VertexDecision.Trace.Build
