import VertexDecision.UniversalRoofPolicy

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

def restrictArrow (D : Direction v b) : Direction u a where
  forward f i j := D.forward (e f) (n i) (n j)
  reverse l x y := D.reverse ((adj _ _).mp l) ((inc _ _).mp x) ((inc _ _).mp y)
  opposite k l x y s t := D.opposite (e.injective.ne k) ((adj _ _).mp l) ((inc _ _).mp x)
    ((inc _ _).mp y) ((inc _ _).mp s) ((inc _ _).mp t)
  through k l h x y z := D.through (n.injective.ne k) ((adj _ _).mp l) ((adj _ _).mp h)
    ((inc _ _).mp x) ((inc _ _).mp y) ((inc _ _).mp z)

def renameFrame (d : Frame G W) : Frame F V where
  triple f := (n.symm (d.triple (e f)).1,n.symm (d.triple (e f)).2.1,n.symm (d.triple (e f)).2.2)
  nextTo f i := (n.symm (d.nextTo (e f) (n i)).1,n.symm (d.nextTo (e f) (n i)).2)
  around i f := d.around (n i) (e f)

theorem oriented {D : Direction v b} {d : Frame G W} (h : Faithful D d) :
    Faithful (restrictArrow e n inc adj D) (renameFrame e n d) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro f i p
    obtain ⟨g,m,s⟩ := h.ports.out ((inc _ _).mp p)
    refine ⟨(adj _ _).mpr ?_,(inc _ _).mpr ?_,?_⟩
    all_goals simp only [renameFrame,restrictArrow,Equiv.apply_symm_apply]
    all_goals assumption
  · intro f i p
    obtain ⟨g,m,s⟩ := h.ports.incoming ((inc _ _).mp p)
    refine ⟨(adj _ _).mpr ?_,(inc _ _).mpr ?_,?_⟩
    all_goals simp only [renameFrame,restrictArrow,Equiv.apply_symm_apply]
    all_goals assumption
  · intro f
    obtain ⟨g,s⟩ := h.triple (e f)
    refine ⟨(inc _ _).mpr ?_,?_⟩
    · simpa only [renameFrame,Equiv.apply_symm_apply]
    simp only [renameFrame,Equiv.apply_symm_apply,s]
  · intro i
    obtain ⟨f,g,t⟩ := h.order.first (n i)
    refine ⟨e.symm f,(inc _ _).mpr ?_,?_⟩ <;> simp only [renameFrame,Equiv.apply_symm_apply] <;> assumption
  · intro i f g p q t
    exact e.injective (h.order.unique ((inc _ _).mp p) ((inc _ _).mp q) t)
  intro i f g k p q t
  apply h.order.advance (e.injective.ne k) ((inc _ _).mp p) ((inc _ _).mp q)
  simpa only [renameFrame,Equiv.apply_symm_apply] using (inc _ _).mp t

def renameTree (T : StrictTree.Tree G) : StrictTree.Tree F where
  root := e.symm T.root
  parent i := e.symm (T.parent (e i))
  rank i := T.rank (e i)
  down i k := by
    rw [e.apply_symm_apply]
    exact T.down _ (fun l => k (e.eq_symm_apply.mpr l))

theorem renameTree_adj (T : StrictTree.Tree G) (i j : F) :
    (renameTree e T).adj i j ↔ T.adj (e i) (e j) := by
  simp [StrictTree.Tree.adj,renameTree,e.eq_symm_apply,e.symm_apply_eq]

end VertexDecision.Universal.WideTime

