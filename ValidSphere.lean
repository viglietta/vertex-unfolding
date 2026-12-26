import ValidCriterion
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

namespace readTable

theorem starT (h : readTable w a) (b : Ix w i) : Test w fun x => star (a x) (i x) := by
  apply Test.and
  · apply h.faces.some
    intro B u m f e p
    exact (h.via m e).uses (f:=f) p (b.via m e)
  apply Test.and _ (h.links b)
  apply h.faces.all
  intro B u m f e p
  have s := h.via m e
  have f0 : Ix u f := p
  have i0 := b.via m e
  apply Test.imp (s.uses f0 i0)
  apply s.verts.two (fun _ => Source.key_inj)
  intro C v j y k q
  have t := s.via j k
  exact (t.side (j:=y) (i0.via j k) q).and (t.uses (i:=y) (f0.via j k) q)

theorem rimT (h : readTable w a) (r : Ix w f) (p : Ix w i) (q : Ix w j) :
    Test w fun x => rim (a x) (f x) (i x) (j x) := by
  apply Test.imp (h.uses r p)
  apply Test.imp (h.uses r q)
  apply Test.and _ ((h.side p q).imp (h.convex r p q))
  apply h.verts.walk (fun _ => Source.key_inj) p q
  intro B u m l k e t v
  have s := h.via m e
  have g := r.via m e
  exact (s.side (i:=l) (j:=k) t v).and ((s.uses (i:=l) g t).and (s.uses (i:=k) g v))

theorem panelT (h : readTable w a) (p : Ix w f) : Test w fun x => panel (a x) (f x) := by
  apply Test.and
  · apply h.verts.some
    intro B u m i e t
    exact (h.via m e).uses (i:=i) (p.via m e) t
  apply Test.and (h.planar p)
  apply h.verts.all
  intro B u m i e t
  have s := h.via m e
  apply s.verts.all
  intro C v j y k q
  exact (s.via j k).rimT (i:=fun x => i (j x)) (j:=y) ((p.via m e).via j k) (t.via j k) q

theorem junctionT (h : readTable w a) (p : Ix w f) (q : Ix w g) (b : Ix w i) (c : Ix w j) :
    Test w fun x => junction (a x) (f x) (g x) (i x) (j x) := by
  apply Test.imp (Test.distinct b c)
  apply Test.imp (h.uses p b)
  apply Test.imp (h.uses p c)
  apply Test.imp (h.uses q b)
  apply Test.imp (h.uses q c)
  apply Test.and _ ((h.across p q).or (h.across q p))
  apply h.verts.all
  intro B u m y e t
  have s := h.via m e
  have yy : Ix u y := t
  exact (s.uses (p.via m e) yy).imp ((s.uses (q.via m e) yy).imp
    ((Test.sameIx yy (b.via m e)).or (Test.sameIx yy (c.via m e))))

theorem jointT (h : readTable w a) (p : Ix w f) (q : Ix w g) :
    Test w fun x => joint (a x) (f x) (g x) := by
  apply Test.and (h.supports p q)
  apply Test.imp (Test.distinct p q)
  apply h.verts.all
  intro B u m i e t
  have s := h.via m e
  apply s.verts.all
  intro C v j y k r
  exact (s.via j k).junctionT (i:=fun x => i (j x)) (j:=y)
    ((p.via m e).via j k) ((q.via m e).via j k) (t.via j k) r

theorem surviveT {l : ∀ x, (a x).Vertices} (h : readTable w a) (p : Ix w i) (q : Ix w j)
    (b : Ix w k) (c : Ix w l) :
    Test w fun x => survive (a x) (i x) (j x) (k x) (l x) := by
  apply Test.imp (Test.distinct p b)
  apply Test.imp (Test.distinct p c)
  apply Test.imp (Test.distinct q b)
  apply Test.imp (Test.distinct q c)
  apply h.verts.walk (fun _ => Source.key_inj) p q
  intro B u m i j e t v
  have s := h.via m e
  have b0 := b.via m e
  have c0 := c.via m e
  have ii : Ix u i := t
  have jj : Ix u j := v
  exact (s.side ii jj).and ((Test.distinct ii b0).and ((Test.distinct ii c0).and
    ((Test.distinct jj b0).and (Test.distinct jj c0))))

theorem networkT (h : readTable w a) (p : Ix w i) (q : Ix w j) :
    Test w fun x => network (a x) (i x) (j x) := by
  apply Test.and
  · apply Test.imp (h.side p q)
    apply h.faces.two (fun _ => Source.key_inj)
    intro B u m f e t
    have s := h.via m e
    exact (s.uses (f:=f) t (p.via m e)).and (s.uses (f:=f) t (q.via m e))
  apply Test.and
  · apply h.verts.walk (fun _ => Source.key_inj) p q
    intro B u m i j e t v
    exact (h.via m e).side (i:=i) (j:=j) t v
  apply h.verts.all
  intro B u m i e t
  have s := h.via m e
  apply s.verts.all
  intro C v j y k r
  exact (s.via j k).surviveT (k:=fun x => i (j x)) (l:=y)
    ((p.via m e).via j k) ((q.via m e).via j k) (t.via j k) r

theorem sphereT (h : readTable w a) : Test w fun x => Sphere (a x) := by
  refine Test.iff (P:=fun x => Checks (a x)) ?_ fun x => criterion (a x)
  apply Test.and h.distinct
  apply Test.and
  · apply h.verts.all
    intro B u m i e t
    exact (h.via m e).starT (i:=i) t
  apply Test.and
  · apply h.faces.all
    intro B u m f e t
    exact (h.via m e).panelT (f:=f) t
  apply Test.and
  · apply h.faces.all
    intro B u m i e t
    have s := h.via m e
    apply s.faces.all
    intro C v j y k r
    exact (s.via j k).jointT (f:=fun x => i (j x)) (g:=y) (t.via j k) r
  apply Test.and
  · apply h.verts.all
    intro B u m i e t
    have s := h.via m e
    apply s.verts.all
    intro C v j y k r
    exact (s.via j k).networkT (i:=fun x => i (j x)) (j:=y) (t.via j k) r
  exact h.euler.and ((Test.le (Len.const 4) h.vlen).iff fun x => by simp [Table.Vertices])

end readTable

end
end VertexMachine.Check
