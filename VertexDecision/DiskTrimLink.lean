import VertexDecision.DiskTrimLinkStep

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

local notation "E26" => L.trimEdge special sel order chart C count g
local notation "U26" => L.trimUses special sel order chart C count g

local notation "E28" => L.shellEdge special sel order (standard sel) C count
local notation "U28" => L.shellUses special sel order (standard sel) C count
local notation "OldNode" => IndexF U P sel ⊕ SurfaceV V P B sel
local notation "NewNode" => TrimF U P sel ⊕ TrimV V P B sel
local notation "Path26" => (fun x => ReflTransGen (linkEdges U26 E26 x))

theorem trim_entry (d : UnitDisk P sel) (i : Fin 3) (a : Trim.LinkNode)
    (h : linkNodes (Trim.has (g d)) (Trim.edge (g d)) (.inl i) a) :
    let x := socket (V:=V) (B:=B) sel d (chart d i)
    ∃ u, linkNodes U28 E28 (original sel x) u ∧
      Path26 (.inl x) (trimReplace sel x u) (trimLocal sel chart d a) := by
  let j := chart d i + 1
  have ne : chart d i ≠ j := (by decide : ∀ i : Fin 3, i ≠ i+1) _
  refine ⟨.inr (original sel (socket sel d j)),?_,?_⟩
  · exact .inr ⟨d,_,_,.inl (.boundary _ _ ne),rfl,rfl⟩
  rw [trim_retain]
  exact L.trim_rim_path special sel order chart C count g d i j ne a h

theorem trim_access (x : CoreV V P B sel) (a : NewNode)
    (h : linkNodes U26 E26 (.inl x) a) :
    ∃ u, linkNodes U28 E28 (original sel x) u ∧
      Path26 (.inl x) (trimReplace sel x u) a := by
  rcases a with (f|⟨d,f⟩)|(y|y)
  · exact ⟨.inl (.inl f),h,.refl⟩
  · obtain ⟨i|i,t,e⟩ := h
    · cases e
      exact L.trim_entry special sel order chart C count g d i (.inl f) t
    cases e
  · refine ⟨.inr (original sel y),
      (L.trim_edge_core special sel order chart C count g x y).mp h,?_⟩
    rw [trim_retain]
  rcases h with ⟨_,_,_,_,e⟩|⟨d,i|i,j,t,e,k⟩
  · cases e
  · cases e
    rw [← k]
    exact L.trim_entry special sel order chart C count g d i (.inr j) t
  cases e

theorem trim_links (x : TrimV V P B sel) (a b : NewNode)
    (h : linkNodes U26 E26 x a) (k : linkNodes U26 E26 x b) :
    ReflTransGen (linkEdges U26 E26 x) a b := by
  rcases x with x|⟨d,i⟩
  · obtain ⟨u,p,l⟩ := L.trim_access special sel order chart C count g x a h
    obtain ⟨v,q,m⟩ := L.trim_access special sel order chart C count g x b k
    exact ReflTransGen.trans (L.trim_backward special sel order chart C count g l)
      (ReflTransGen.trans (L.trim_convert special sel order chart C count g x u v p q) m)
  exact L.trim_inner_links special sel order chart C count g d i a b h k

end VertexDecision.Cap.Outline
