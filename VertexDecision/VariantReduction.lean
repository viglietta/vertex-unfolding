import VertexDecision.Variants

noncomputable section
namespace VertexDecision.Variants
open Flare ContactOptions StrictTree

abbrev Index := Bool × Bool × Bool × Option (Bool × Bool)

def compress (p : Policy) : Index :=
  (p.faceUp,p.surface,p.points,if p.tree then none else some (p.fan,p.planar))

def expand (i : Index) : Policy :=
  match i with
  | (a,b,c,none) => ⟨a,b,false,false,c,true⟩
  | (a,b,c,some (u,v)) => ⟨a,b,u,v,c,false⟩

theorem index_count : Fintype.card Index = 40 := by
  simp [Index]

theorem round_trip (i : Index) : compress (expand i) = i := by
  rcases i with ⟨a,b,c,_|⟨d,e⟩⟩ <;> rfl

theorem round_trip_policy (p : Policy) : expand (compress p) = p.canonical := by
  rcases p with ⟨a,b,c,d,e,_|_⟩ <;> rfl

variable {F V : Type} {u : F → V → Prop} {z : F → V → V2}
  {data : Frame F V}

theorem compress_iff (p : Policy) :
    Accept (expand (compress p)) data u z ↔ Accept p data u z := by
  rw [round_trip_policy,normalize]

def Unfolds (p : Policy) (data : Frame F V) (pos : V → V3) (u : F → V → Prop) : Prop :=
  ∃ D : Development (FaceOn pos u), D.connected ∧ Accept p data u (placed pos u D)

theorem unfold_iff (p : Policy) (data : Frame F V) (pos : V → V3) (u : F → V → Prop) :
    Unfolds (expand (compress p)) data pos u ↔ Unfolds p data pos u :=
  exists_congr fun _ => and_congr_right' (compress_iff p)

private theorem options_iff [Fintype F] [Fintype V] {pos : V → V3} (p : Policy) (data : Frame F V)
    {face : F → V3 → Prop} {adj : V → V → Prop} (P : PolyhedralSphere face pos u adj) :
    Unfolds p data pos u ↔ ContactOptions.Opens pos u p.points p.tree (LocalRules p data u) :=
  (without_extreme P _ _ _).symm

theorem all_from_extremes [Fintype F] {pos : V → V3} (inj : Function.Injective pos)
    {yes : Prop}
    (positive : yes → ∃ (z : F → V → V2) (T : StrictTree.Tree F) (j : V → F → F → Prop),
      StrictTree.Metric pos u z ∧ Exact u z T ∧ Groups u z j ∧ Up data z ∧ OnSurface data j)
    (negative : ∀ D : Development (FaceOn pos u), D.connected → yes)
    (p : Policy) : Unfolds p data pos u ↔ yes := by
  constructor
  · rintro ⟨D,c,_⟩
    exact negative D c
  intro sat
  obtain ⟨z,T,j,metric,strict,group,a,b⟩ := positive sat
  obtain ⟨D,c,e⟩ := ETR.Hinge.witness inj (conditions_of_exact metric strict)
  refine ⟨D,c,?_⟩
  rw [show placed pos u D = z from funext fun i => funext (e i)]
  exact strongest_all strict group a b p

open ETR ContactOptions.Printer

theorem placement_iff [Fintype F] [Fintype V] [DecidableEq F] [DecidableEq V]
    (fs : List F) (vs : F → List V) (pos : V → Point) (root : F)
    (full : ∀ i, i ∈ fs) {face : F → V3 → Prop} {adj : V → V → Prop}
    (P : PolyhedralSphere face (spatial ∘ pos) (uses vs) adj)
    (p : Policy) (data : Frame F V) :
    Unfolds p data (spatial ∘ pos) (uses vs) ↔
      ∃ w, (build fs vs pos root p.points p.tree).eval w ∧
        LocalRules p.canonical data (uses vs) (coords w) := by
  rw [← unfold_iff p,round_trip_policy,options_iff _ _ P]
  have a : p.canonical.points = p.points := by unfold Policy.canonical; split <;> rfl
  have b : p.canonical.tree = p.tree := by unfold Policy.canonical; split <;> rfl
  rw [a,b]
  exact (correct fs vs full pos root P.distinct p.points p.tree _).symm

end VertexDecision.Variants
