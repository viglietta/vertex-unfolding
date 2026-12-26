import VertexDecision.DiskShortAdj

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare Relation
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

variable {V T P B U : Type} {r : T}
    (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (chart : Chart P sel)
    [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (g : UnitDisk P sel → Fin 3)

local notation "E26" => L.shortEdge special sel order chart C count g
local notation "U26" => L.shortUses special sel order chart C count g

local notation "E28" => L.shellEdge special sel order (standard sel) C count
local notation "U28" => L.shellUses special sel order (standard sel) C count
local notation "OldNode" => IndexF U P sel ⊕ SurfaceV V P B sel
local notation "NewNode" => ShortF U P sel ⊕ ShortV V P B sel
local notation "Path26" => (fun x => ReflTransGen (linkEdges U26 E26 x))

def shortLocal (d : UnitDisk P sel) : ShortBand.LinkNode → NewNode
  | .inl f => .inl (.inr (d,f))
  | .inr i => .inr (shortPoint sel chart d i)

theorem short_local_path (d : UnitDisk P sel) (i : ShortBand.Pt) (a b : ShortBand.LinkNode)
    (h : linkNodes (ShortBand.has (g d)) (ShortBand.edge (g d)) i a)
    (k : linkNodes (ShortBand.has (g d)) (ShortBand.edge (g d)) i b) :
    Path26 (shortPoint sel chart d i) (shortLocal sel chart d a) (shortLocal sel chart d b) := by
  refine ReflTransGen.lift (p := linkEdges U26 E26 (shortPoint sel chart d i))
    (shortLocal sel chart d) ?_ _ _ (ShortBand.links (g d) i a b h k)
  rintro (f|j) (w|l) e <;> simp only [linkEdges] at e
  · exact ⟨⟨_,e.1,rfl⟩,.inr ⟨d,_,_,e.2.1,rfl,rfl⟩,⟨_,e.2.2,rfl⟩⟩
  exact ⟨⟨_,e.1,rfl⟩,.inr ⟨d,_,_,e.2.1,rfl,rfl⟩,⟨_,e.2.2,rfl⟩⟩

theorem short_rim_path (d : UnitDisk P sel) (i j : Fin 3) (ne : chart d i ≠ j)
    (a : ShortBand.LinkNode) (h : linkNodes (ShortBand.has (g d)) (ShortBand.edge (g d)) (.inl i) a) :
    Path26 (.inl (socket sel d (chart d i))) (.inr (.inl (socket sel d j)))
      (shortLocal sel chart d a) := by
  have diff : i ≠ (chart d).symm j := fun e => ne ((chart d).eq_symm_apply.mp e)
  have p := L.short_local_path special sel order chart C count g d (.inl i)
    (.inr (.inl ((chart d).symm j))) a (.inl (.boundary _ _ diff)) h
  simpa only [shortLocal,shortPoint,Equiv.apply_symm_apply] using p

theorem short_rim_pair (d : UnitDisk P sel) (i j k : Fin 3) (ne : i ≠ j) (nk : i ≠ k) :
    Path26 (.inl (socket sel d i)) (.inr (.inl (socket sel d j)))
      (.inr (.inl (socket sel d k))) := by
  have e := L.short_rim_path special sel order chart C count g d ((chart d).symm i) j
    (by rwa [Equiv.apply_symm_apply]) (.inr (.inl ((chart d).symm k)))
    (.inl (.boundary _ _ ((chart d).symm.injective.ne nk)))
  simpa only [shortLocal,shortPoint,Equiv.apply_symm_apply] using e

theorem short_inner_node (d : UnitDisk P sel) (i : Option ShortBand.Index) (a : NewNode)
    (h : linkNodes U26 E26 (.inr (d,i)) a) :
    ∃ u, shortLocal sel chart d u = a ∧
      linkNodes (ShortBand.has (g d)) (ShortBand.edge (g d)) (.inr i) u := by
  rcases a with (f|⟨d',f⟩)|y
  · exact False.elim h
  · obtain ⟨k|k,p,e⟩ := h
    · cases e
    cases e
    exact ⟨.inl f,rfl,p⟩
  rcases h with ⟨_,_,_,e,_⟩|⟨d',k|k,j,p,e,rfl⟩
  · cases e
  · cases e
  cases e
  exact ⟨.inr j,rfl,p⟩

theorem short_inner_links (d : UnitDisk P sel) (i : Option ShortBand.Index) (a b : NewNode)
    (h : linkNodes U26 E26 (.inr (d,i)) a) (k : linkNodes U26 E26 (.inr (d,i)) b) :
    Path26 (.inr (d,i)) a b := by
  obtain ⟨u,rfl,p⟩ := L.short_inner_node special sel order chart C count g d i a h
  obtain ⟨v,rfl,q⟩ := L.short_inner_node special sel order chart C count g d i b k
  exact L.short_local_path special sel order chart C count g d (.inr i) u v p q

end VertexDecision.Cap.Outline
