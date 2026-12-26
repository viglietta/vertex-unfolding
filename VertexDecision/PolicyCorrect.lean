import VertexDecision.PolicyFormula

noncomputable section
namespace VertexDecision.PolicyPrint
open Flare Variants ETR

variable {F V : Type}

def assign (y : ContactOptions.Printer.Vars F V → ℝ)
    (c : F → V → ℝ) (r : F → ℝ) : Vars F V → ℝ
  | .inl i => y i
  | .inr (.inl (f,v)) => c f v
  | .inr (.inr f) => r f

theorem vars [Fintype F] [Fintype V] :
    Fintype.card (Vars F V) =
      6 * Fintype.card F * Fintype.card V + 3 * Fintype.card F +
      7 * Fintype.card F ^ 2 + 3 * Fintype.card F ^ 2 * Fintype.card V := by
  simp only [Vars,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

variable [Fintype F] [DecidableEq F] [DecidableEq V]
  (fs : List F) (vs : F → List V) (d : Frame F V) (pos : V → Point) (root : F)
  (full : ∀ i, i ∈ fs) (p : Policy)
include full

theorem extension_iff (y : ContactOptions.Printer.Vars F V → ℝ) :
    (∃ w : Vars F V → ℝ, w ∘ Sum.inl = y ∧ (localTests fs vs d root p).eval w) ↔
      LocalRules p d (uses vs) (ContactOptions.Printer.coords y) := by
  rw [witness_iff p d root]
  constructor
  · rintro ⟨w,rfl,e⟩
    exact ⟨key w,rank w,(eval_local fs vs d w full root p).mp e⟩
  rintro ⟨c,r,h⟩
  exact ⟨assign y c r,rfl,(eval_local fs vs d _ full root p).mpr h⟩

theorem compile_iff (more : (F → V → V2) → Prop) :
    (∃ w, (build fs vs d pos root p).eval w ∧ more (xy w)) ↔
      ∃ y, (ContactOptions.Printer.build fs vs pos root p.points p.tree).eval y ∧
        LocalRules p.canonical d (uses vs) (ContactOptions.Printer.coords y) ∧
        more (ContactOptions.Printer.coords y) := by
  constructor
  · rintro ⟨w,e,m⟩
    rw [build,Formula.eval,Formula.eval_mapVars] at e
    exact ⟨_,e.1,(extension_iff fs vs d root full p.canonical _).mp ⟨w,rfl,e.2⟩,m⟩
  rintro ⟨y,e,l,m⟩
  obtain ⟨w,rfl,h⟩ := (extension_iff fs vs d root full p.canonical y).mpr l
  refine ⟨w,?_,m⟩
  rw [build,Formula.eval,Formula.eval_mapVars]
  exact ⟨e,h⟩

variable [Fintype V] {face : F → V3 → Prop} {adj : V → V → Prop}
  (P : PolyhedralSphere face (spatial ∘ pos) (uses vs) adj)
include P

theorem correct :
    (∃ w, (build fs vs d pos root p).eval w) ↔ Unfolds p d (spatial ∘ pos) (uses vs) := by
  rw [Variants.placement_iff fs vs pos root full P p d]
  simpa only [and_true] using compile_iff fs vs d pos root full p (fun _ => True)

theorem correct_with (more : (F → V → V2) → Prop) :
    (∃ w, (build fs vs d pos root p).eval w ∧ more (xy w)) ↔
    ∃ D : Development (FaceOn (spatial ∘ pos) (uses vs)), D.connected ∧
      Accept p d (uses vs) (ContactOptions.placed _ _ D) ∧ more (ContactOptions.placed _ _ D) := by
  rw [compile_iff fs vs d pos root full p]
  rw [ContactOptions.Printer.correct fs vs full pos root P.distinct p.points p.tree
    (fun z => LocalRules p.canonical d (uses vs) z ∧ more z)]
  rw [ContactOptions.without_extreme P]
  have a : p.canonical.points = p.points := by unfold Policy.canonical; split <;> rfl
  have b : p.canonical.tree = p.tree := by unfold Policy.canonical; split <;> rfl
  refine exists_congr fun D => and_congr_right' ?_
  rw [← Variants.normalize p,Accept,a,b]
  exact and_right_comm

end VertexDecision.PolicyPrint
