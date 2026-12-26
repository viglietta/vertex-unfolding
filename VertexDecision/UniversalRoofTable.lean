import VertexDecision.UniversalRoofContact

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare FrameRecover Variants StrictTree
open scoped Classical
set_option maxHeartbeats 600000
set_option Elab.async false

variable {V F W G : Type}
    {u : F → V → Prop} {v : G → W → Prop}
    {a : V → V → Prop} {b : W → W → Prop}
    (e : F ≃ G) (n : V ≃ W)
    (inc : ∀ i j, u i j ↔ v (e i) (n j))
    (adj : ∀ i j, a i j ↔ b (n i) (n j))

open ContactOptions

include inc in
theorem strongest_pull [Fintype F] {p : V → V3} {q : W → V3} {d : Frame G W}
    (eq : ∀ x, p x = q (n x)) (inj : Function.Injective p)
    (h : Unfolds strongest d q v) (policy : Policy) :
    Unfolds policy (renameFrame e n d) p u := by
  obtain ⟨D,_,⟨j,groups,up,surf,_⟩,rule⟩ := h
  obtain ⟨T,exact⟩ := strict_iff.mp rule
  have rigid : StrictTree.Metric q v (ContactOptions.placed q v D) :=
    fun i x y hx hy => D.rigid i _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact (all_from_extremes inj (yes:=True) (fun _ =>
    ⟨planar e n (ContactOptions.placed q v D),renameTree e T,meetings e n j,metric_pull e n inc eq rigid,
     exact_pull e n inc exact,groups_pull e n inc groups,up_pull e n (up rfl),
     surface_pull e n (surf rfl)⟩) (fun _ _ => trivial) policy).mpr trivial

theorem models_geometric {P : Instance} {t : Table} {task : Prop} (present : t.Represents P) (valid : P.valid)
    (model : ∀ policy, OrdinaryPolicy.Models P policy task) (policy : Policy) :
    FrameInvariant.Geometric t policy ↔ task := by
  obtain ⟨D,d,c⟩ := (model strongest).1
  constructor
  · rintro ⟨_,_,_,z,k,_⟩
    have m : t.unfolds := ⟨z,k⟩
    exact ((model weakest).2 D d c).mpr
      ((OrdinaryPolicy.weakest_iff valid.distinct d).mpr (present.iff.mp m))
  intro yes
  have world := table_sphere t ⟨P,present,valid⟩
  obtain ⟨row,eq,⟨r⟩⟩ := present
  have inc (i j) : t.includes i j ↔ P.uses (r.face i) (r.node j) := by
    rw [← r.uses,Table.includes,Table.atFace row eq]
    simp [Fin.val_inj]
  have adj (x y) : Rim.byRows t.includes x y ↔ P.adj (r.node x) (r.node y) := by
    rw [← Rim.byRows_eq valid]
    exact Rim.byRows_resp r.face r.node inc x y
  have pos (x) : (ETR.spatial ∘ t.coordinates.get) x = (ETR.spatial ∘ P.coord) (r.node x) :=
    congrArg ETR.spatial ((Table.atVertex row eq x).trans (r.coord x))
  exact ⟨_,_,oriented r.face r.node inc adj c,strongest_pull r.face r.node inc pos world.distinct
    (((model strongest).2 D d c).mp yes) policy⟩

end VertexDecision.Universal.WideTime

