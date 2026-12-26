import VertexDecision.FrameInvariant
import VertexDecision.StripBuildResult

namespace VertexDecision.OrdinaryPolicy
open Flare FrameRecover Variants ContactOptions StrictTree

variable {F V : Type} {u : F → V → Prop} {p : V → V3}

theorem all_contacts (inj : Function.Injective p) (z : Development (FaceOn p u))
    (ok : z.connected) :
    Groups u (placed p u z) (fun v i j => Link u (placed p u z) i j v) := by
  refine ⟨fun _ _ h => ⟨h,h,rfl⟩,?_,?_,fun _ _ _ h => h,matching_paths inj z ok⟩
  · exact fun _ _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  exact fun _ _ _ _ h k => ⟨h.1,k.2.1,h.2.2.trans k.2.2⟩

theorem weakest_iff (inj : Function.Injective p) (d : Frame F V) :
    Unfolds weakest d p u ↔ ∃ z : Development (FaceOn p u), z.connected := by
  refine ⟨fun ⟨z,k,_⟩ => ⟨z,k⟩,?_⟩
  rintro ⟨z,k⟩
  exact ⟨z,k,⟨_,all_contacts inj z k,by simp [weakest]⟩,by simp [Rules,weakest]⟩

theorem has_frame [Fintype F] [Fintype V] {s : F → V3 → Prop} {a : V → V → Prop}
    (h : PolyhedralSphere s p u a) :
    ∃ (D : Direction u a) (d : Frame F V), Faithful D d := by
  classical
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 4) h.size)
  obtain ⟨f,_⟩ := h.surface v
  let fs : FrameRecover.Index F := ⟨Finset.univ.toList,f,by simp⟩
  let vs : FrameRecover.Index V := ⟨Finset.univ.toList,v,by simp⟩
  obtain ⟨D,c⟩ := make_correct fs vs u a h
  exact ⟨D,_,c⟩

def Models (P : Instance) (policy : Policy) (task : Prop) :=
  (∃ (D : Direction P.uses P.adj) (d : Frame P.F P.N), Faithful D d) ∧
    ∀ D : Direction P.uses P.adj, ∀ d, Faithful D d →
      (task ↔ Unfolds policy d (ETR.spatial ∘ P.coord) P.uses)

theorem ordinary {P : Instance} (h : P.valid) {task : Prop} (ok : task ↔ P.unfolds) :
    Models P weakest task :=
  ⟨has_frame h,fun _ d _ => ok.trans (weakest_iff h.distinct d).symm⟩

theorem strip :
    ∃ c : ℕ, ∀ {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V),
      let s := inputLength t
      ∃ P : Instance, P.valid ∧
        (∀ f, Flags.mass (P.uses f) ≤ 18) ∧
        (∀ v, Flags.mass (P.adj v) ≤ 28) ∧ (∃ v, Flags.mass (P.adj v) = 28) ∧
        Fintype.card P.F + Fintype.card P.N ≤ c*s^2 ∧
        ETR.CoordBound P.coord (c*s^44) ∧
        Models P weakest (∃ x, t.eval x) := by
  obtain ⟨c,b⟩ := strip_polynomial_output
  refine ⟨c,?_⟩
  intro V _ _ t
  obtain ⟨P,⟨h,f,v,j⟩,size,coord,answer⟩ := b t
  exact ⟨P,h,f,v,j,size,coord,ordinary h answer⟩

theorem weakest_table (t : Table) (ok : t.valid) :
    FrameInvariant.Geometric t weakest ↔ t.unfolds := by
  have h := table_sphere t ok
  obtain ⟨D,d,c⟩ := has_frame h
  exact ⟨fun ⟨_,e,_,k⟩ => (weakest_iff h.distinct e).mp k,
    fun k => ⟨D,d,c,(weakest_iff h.distinct d).mpr k⟩⟩

end VertexDecision.OrdinaryPolicy
