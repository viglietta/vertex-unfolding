import VertexDecision.UniversalTrunkReach
import VertexDecision.UniversalRoute

noncomputable section
namespace VertexDecision.Universal.Trunk
open Trace Trace.Build Relation
open VertexDecision.Array.Spine (Body Hinge)
open scoped Classical

variable {F : Type} {L : ℕ} {D : Board F}

def extension (D : Board F) (anchor : Body L → F) :
    Cap.Links F (Fin D.pins.length ⊕ Hinge L) where
  left := Sum.elim D.graph.left (fun e => anchor ((VertexDecision.Array.Spine.graph L).left e))
  right := Sum.elim D.graph.right (fun e => anchor ((VertexDecision.Array.Spine.graph L).right e))

theorem enlarged [Fintype F] (anchor : Body L → F)
    (span : ∀ i, ∃ v, ReflTransGen D.adj i (anchor v))
    (count : D.pins.length + Fintype.card (Body L) = Fintype.card F) :
    (extension D anchor).Tree := by
  let G := extension D anchor
  have within (i : F) : ∃ v, ReflTransGen G.Adj i (anchor v) := by
    obtain ⟨v,h⟩ := span i
    refine ⟨v,ReflTransGen.mono ?_ _ _ h⟩
    rintro x y ⟨p,w,e⟩
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp w
    exact ⟨.inl k,e⟩
  have across (v w : Body L) : ReflTransGen G.Adj (anchor v) (anchor w) := by
    refine ReflTransGen.lift anchor ?_ v w ((VertexDecision.Array.Spine.tree L).1 v w)
    rintro x y ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact G.edge (.inr e)
    exact ⟨.inr e,.inr ⟨rfl,rfl⟩⟩
  apply G.tree
  · intro i j
    obtain ⟨v,a⟩ := within i
    obtain ⟨w,b⟩ := within j
    exact (a.trans (across v w)).trans (G.reverse b)
  rw [Fintype.card_sum,Fintype.card_fin,(VertexDecision.Array.Spine.counts _).2,Nat.add_assoc]
  rw [(VertexDecision.Array.Spine.counts _).1] at count
  exact count

theorem no_detour (anchor : Body L → F) (tree : (extension D anchor).Tree)
    (e : Fin D.pins.length) :
    ¬ ReflTransGen (D.graph.erase e).Adj (D.graph.left e) (D.graph.right e) := by
  intro h
  apply tree.2 (.inl e)
  refine ReflTransGen.mono ?_ _ _ h
  rintro i j ⟨⟨k,ne⟩,s⟩
  exact ⟨⟨.inl k,fun eq => ne (Sum.inl.inj eq)⟩,s⟩

theorem tree (u : ℤ) (feed : Feed L) :
    (extension (board u L feed) (root (L:=L))).Tree :=
  enlarged root (fun i => ⟨body i,(joined u feed i).path⟩) (balance u feed)

theorem forest (u : ℤ) (feed : Feed L) :
    let G := (board u L feed).graph
    ∀ e, ¬ ReflTransGen (G.erase e).Adj (G.left e) (G.right e) :=
  no_detour root (tree u feed)

end VertexDecision.Universal.Trunk
