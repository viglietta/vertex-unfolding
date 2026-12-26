import VertexDecision.UniversalDecorTimeLinks

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Decor.Time
open Cap
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word}
  {q : A → Job} {m : A → ℕ}
  {p : ∀ x, Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
  {b : ∀ x, Branch (q x).a.D (q x).d}
  {e : ∀ x, (q x).Strut} {f : ∀ x, (q x).Post}

namespace Job

abbrev I (q : Job) := Fin (Fintype.card q.Post)
abbrev K (q : Job) := Fin (Fintype.card q.Strut)

def numbered (q : Job) : Links q.I q.K where
  left i := q.postIndex (q.links.left (q.strutIndex.symm i))
  right i := q.postIndex (q.links.right (q.strutIndex.symm i))

theorem exact (q : Job) (i : q.Strut) :
    q.numbered.left (q.strutIndex i) = q.postIndex ((graph q.d q.flip).left i) ∧
    q.numbered.right (q.strutIndex i) = q.postIndex ((graph q.d q.flip).right i) := by
  simp [numbered,links]

theorem adj (q : Job) (x y : q.Post) :
    q.numbered.Adj (q.postIndex x) (q.postIndex y) ↔ q.links.Adj x y := by
  unfold Links.Adj
  constructor
  · rintro ⟨i,k⟩
    exact ⟨q.strutIndex.symm i,by simpa only [numbered,q.postIndex.injective.eq_iff] using k⟩
  rintro ⟨i,k⟩
  refine ⟨q.strutIndex i,?_⟩
  simpa only [numbered,Equiv.symm_apply_apply,q.postIndex.injective.eq_iff] using k

theorem tree (q : Job) (root : q.Post) (t : q.links.Tree) : q.numbered.Tree := by
  apply Links.tree
  · intro x y
    obtain ⟨i,rfl⟩ := q.postIndex.surjective x
    obtain ⟨j,rfl⟩ := q.postIndex.surjective y
    induction t.1 i j with
    | refl => exact .refl
    | tail _ s ih => exact ih.tail ((q.adj _ _).mpr s)
  simpa only [K,I,Fintype.card_fin] using q.links.tree_card root t

def faceLine (q : Job) (i : q.I) :=
  pairWords (Binary.number i.val) (q.postName (q.postIndex.symm i))

def edgeLine (q : Job) (i : q.K) :=
  pairWords (Binary.number i.val) (pairWords (q.strutName (q.strutIndex.symm i))
    (pairWords (Binary.number (q.numbered.left i).val) (Binary.number (q.numbered.right i).val)))

def output (q : Job) := pairWords
  (encodeList ((List.finRange (Fintype.card q.Post)).map q.faceLine))
  (encodeList ((List.finRange (Fintype.card q.Strut)).map q.edgeLine))

theorem face_at (q : Job) (i : q.Post) :
    q.faceLine (q.postIndex i) = pairWords (Binary.number (q.postIndex i).val) (q.postName i) := by
  simp only [faceLine,Equiv.symm_apply_apply]

theorem edge_at (q : Job) (i : q.Strut) :
    q.edgeLine (q.strutIndex i) = pairWords (Binary.number (q.strutIndex i).val)
      (pairWords (q.strutName i)
        (pairWords (Binary.number (q.postIndex ((graph q.d q.flip).left i)).val)
          (Binary.number (q.postIndex ((graph q.d q.flip).right i)).val))) := by
  simp only [edgeLine,Equiv.symm_apply_apply,(q.exact i).1,(q.exact i).2]

end Job

theorem faceLinesT (h : Fast w fun x => (q x).input) :
    Rows w (fun x => List.finRange (Fintype.card (q x).Post)) (fun x => (q x).faceLine) := by
  apply Rows.transform (VertexMachine.enum (postsT h).count)
  intro B v j i s t
  exact (emitNat t).pair (((postsT h).via j s).backward (i:=i) t)

theorem edgeLinesT (h : Fast w fun x => (q x).input) :
    Rows w (fun x => List.finRange (Fintype.card (q x).Strut)) (fun x => (q x).edgeLine) := by
  apply Rows.transform (VertexMachine.enum (strutsT h).count)
  intro B v j i s t
  have a := ((strutsT h).via j s).backward (i:=i) t
  have k := (postsT h).via j s
  exact (emitNat t).pair (a.pair ((emitNat (k.forward (leftT (h.via j s) a))).pair
    (emitNat (k.forward (rightT (h.via j s) a)))))

theorem outputT (h : Fast w fun x => (q x).input) :
    Fast w fun x => (q x).output := (faceLinesT h).pair (edgeLinesT h)

end VertexDecision.Universal.Decor.Time
