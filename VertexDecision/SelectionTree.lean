import VertexDecision.InducedTree
import VertexDecision.TrimPlateFormula

noncomputable section
namespace VertexDecision.Variants
open Flare ContactOptions Relation
variable {F V U : Type} {u : F → V → Prop} {z : F → V → V2}
    {j : V → F → F → Prop} {data : Frame F V} {p : Policy}

def Frame.restrict (d : Frame F V) (e : U ↪ F) : Frame U V :=
  ⟨d.triple ∘ e,d.nextTo ∘ e,fun v => d.around v ∘ e⟩

theorem Groups.forced (h : Groups u z j)
    {T : StrictTree.Tree F} (t : Full u z T) {a b : F}
    (edge : T.adj a b) : ∃ v, j v a b := by
  let G := fun a b => ∃ v, j v a b
  have sym (i k : F) (s : G i k) : G k i := by
    obtain ⟨v,f⟩ := s
    exact ⟨v,h.symmetric _ _ _ f⟩
  have sub (i k : F) (ne : i ≠ k) (s : G i k) : T.adj i k := by
    obtain ⟨v,f⟩ := s
    exact (t _ _ ne).mpr (contact_meets ⟨v,h.matchAt _ _ _ f⟩)
  have par := forced_parent h.connected sym sub
  rcases edge with ⟨g,rfl⟩|⟨g,rfl⟩
  · exact par _ g
  exact sym _ _ (par _ g)

theorem restrict_tree [Fintype U] [Nonempty U] (e : U ↪ F)
    (ok : Accept p data u z) (tree : p.tree = true)
    (connected : Connected (u ∘ e) (z ∘ e)) :
    Accept p (data.restrict e) (u ∘ e) (z ∘ e) := by
  obtain ⟨⟨j,h,up,surf,_⟩,pt,all⟩ := ok
  obtain ⟨T,t⟩ := all tree
  have paths (x y : U) :
      ReflTransGen (fun i k => T.adj (e i) (e k)) x y := by
    induction connected x y with
    | refl => exact .refl
    | @tail a b _ g ih =>
      by_cases r : a = b
      · subst b
        exact ih
      exact ih.tail ((t _ _ (e.injective.ne r)).mpr (contact_meets g))
  obtain ⟨S,s⟩ := T.induced e paths
  have full : Full (u ∘ e) (z ∘ e) S :=
    fun i k ne => (s i k).trans (t _ _ (e.injective.ne ne))
  let join := fun v i k => j v (e i) (e k)
  have g : Groups (u ∘ e) (z ∘ e) join :=
    ⟨fun _ _ r => h.reflexive _ _ r,fun _ _ _ r => h.symmetric _ _ _ r,
      fun _ _ _ _ r q => h.transitive _ _ _ _ r q,fun _ _ _ r => h.matchAt _ _ _ r,
      fun x y => ReflTransGen.mono (fun _ _ r => h.forced t r) _ _ (paths x y)⟩
  have a := tree_order full g (data.restrict e)
  exact ⟨⟨join,g,fun r i => up r (e i),fun r v i k l m => surf r v (e i) (e k) (e l) (e m),
    fun _ => a.1,fun _ => a.2⟩,fun r i k ne => pt r _ _ (e.injective.ne ne),fun _ => ⟨S,full⟩⟩

theorem tree_selection [Fintype U] [Nonempty U] {P : Instance}
    {e : U ↪ P.F} (ok : P.valid) (keep : P.preserves e) (tree : p.tree = true)
    {d : Frame P.F P.N} (a : Unfolds p d (ETR.spatial ∘ P.coord) P.uses) :
    Unfolds p (d.restrict e) (ETR.spatial ∘ P.coord) (P.uses ∘ e) := by
  obtain ⟨x,c,h⟩ := a
  obtain ⟨v,conn,place⟩ := keep x c
  refine ⟨v,conn,?_⟩
  have eq : placed (ETR.spatial ∘ P.coord) (P.uses ∘ e) v =
      placed (ETR.spatial ∘ P.coord) P.uses x ∘ e := by
    funext i y
    simp only [placed,Function.comp_apply,place]
  have path := matching_paths (u:=P.uses ∘ e) ok.distinct v conn
  rw [eq] at path ⊢
  exact restrict_tree e h tree path

end VertexDecision.Variants
