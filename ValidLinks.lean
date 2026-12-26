import ValidInput
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR Flare Flare.Sections Relation

namespace VertexMachine.Check
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word}
   {a : A → Table} {i j k : ∀ x, (a x).Vertices} {f g : ∀ x, (a x).Faces}

abbrev Node (t : Table) := t.Faces ⊕ t.Vertices

def nodeCode (t : Table) : Node t → Word := Board.sum key key

theorem inject (t : Table) : Function.Injective (nodeCode t) :=
  Source.sum_inj Source.key_inj Source.key_inj

theorem is_node (t : Table) (x : t.Vertices) (v : Node t) :
    linkNodes t.includes (edge t) x v ↔
    (∃ f, v = .inl f ∧ t.includes f x) ∨ (∃ y, v = .inr y ∧ edge t x y) := by
  cases v <;> simp [linkNodes]

theorem is_arc (t : Table) (x : t.Vertices) (v w : Node t) :
    linkEdges t.includes (edge t) x v w ↔
    ∃ f y, ((v = .inl f ∧ w = .inr y) ∨ (w = .inl f ∧ v = .inr y)) ∧
      t.includes f x ∧ edge t x y ∧ t.includes f y := by
  cases v <;> cases w <;> simp [linkEdges]

namespace readTable

variable {v z : ∀ x, Node (a x)}

theorem nodeEq (p : Fast w fun x => nodeCode (a x) (v x))
    (q : Fast w fun x => nodeCode (a x) (z x)) :
    Test w fun x => v x = z x :=
  Test.ofBit (p.eq q) fun x => by simp [(inject _).eq_iff]

theorem asFace (p : Ix w f) : Fast w fun x => nodeCode (a x) (.inl (f x)) :=
  (Fast.const [false]).cat p

theorem asVert (p : Ix w i) : Fast w fun x => nodeCode (a x) (.inr (i x)) :=
  (Fast.const [true]).cat p

theorem link (h : readTable w a) (b : Ix w i)
    (p : Fast w fun x => nodeCode (a x) (v x)) :
    Test w fun x => linkNodes (a x).includes (edge (a x)) (i x) (v x) := by
  refine Test.iff (P:=fun x => (∃ f, v x = .inl f ∧ (a x).includes f (i x)) ∨
    (∃ y, v x = .inr y ∧ edge (a x) (i x) y)) ?_ fun _ => (is_node _ _ _).symm
  apply Test.or
  · apply h.faces.some
    intro B u m f e t
    exact (nodeEq (p.via m e) (asFace (a:=fun x => a (m x)) (f:=f) t)).and
      ((h.via m e).uses (f:=f) t (b.via m e))
  apply h.verts.some
  intro B u m y e t
  exact (nodeEq (p.via m e) (asVert (a:=fun x => a (m x)) (i:=y) t)).and
    ((h.via m e).side (j:=y) (b.via m e) t)

theorem arc (h : readTable w a) (b : Ix w i)
    (p : Fast w fun x => nodeCode (a x) (v x))
    (q : Fast w fun x => nodeCode (a x) (z x)) :
    Test w fun x => linkEdges (a x).includes (edge (a x)) (i x) (v x) (z x) := by
  refine Test.iff (P:=fun x => ∃ f y, ((v x = .inl f ∧ z x = .inr y) ∨
    (z x = .inl f ∧ v x = .inr y)) ∧ (a x).includes f (i x) ∧
      edge (a x) (i x) y ∧ (a x).includes f y) ?_ fun _ => (is_arc _ _ _ _).symm
  apply h.faces.some
  intro B u m f e t
  have r := h.via m e
  apply r.verts.some
  intro C o l y k s
  have d := r.via l k
  have a1 := (p.via m e).via l k
  have a2 := (q.via m e).via l k
  have ii := (b.via m e).via l k
  have ff : Ix o fun x => f (l x) := t.via l k
  have yy : Ix o y := s
  have cf := asFace (a:=fun x => a (m (l x))) ff
  have cy := asVert (a:=fun x => a (m (l x))) yy
  exact (((nodeEq a1 cf).and (nodeEq a2 cy)).or ((nodeEq a2 cf).and (nodeEq a1 cy))).and
    ((d.uses ff ii).and ((d.side ii yy).and (d.uses ff yy)))

def nodes (h : readTable w a) : Enum w fun x => Node (a x) := h.faces.sum h.verts

theorem linkWalk (h : readTable w a) (b : Ix w i)
    (p : Fast w fun x => nodeCode (a x) (v x))
    (q : Fast w fun x => nodeCode (a x) (z x)) :
    Test w fun x => ReflTransGen (linkEdges (a x).includes (edge (a x)) (i x)) (v x) (z x) := by
  apply h.nodes.walk (fun _ => inject _) p q
  intro B u m f g e t s
  exact (h.via m e).arc (v:=f) (z:=g) (b.via m e) t s

theorem links (h : readTable w a) (b : Ix w i) :
    Test w fun x => ∀ v z, linkNodes (a x).includes (edge (a x)) (i x) v →
      linkNodes (a x).includes (edge (a x)) (i x) z →
      ReflTransGen (linkEdges (a x).includes (edge (a x)) (i x)) v z := by
  apply h.nodes.all
  intro B u m f e t
  have r := h.via m e
  apply r.nodes.all
  intro C o l g k s
  have d := r.via l k
  have ii := (b.via m e).via l k
  have tf : Fast o fun x => nodeCode (a (m (l x))) (f (l x)) := t.via l k
  have tg : Fast o fun x => nodeCode (a (m (l x))) (g x) := s
  exact (d.link ii tf).imp ((d.link ii tg).imp (d.linkWalk ii tf tg))

end readTable

end
end VertexMachine.Check
