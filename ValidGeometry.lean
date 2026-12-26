import ValidPlanes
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

theorem distinct (h : readTable w a) : Test w fun x => Function.Injective (position (a x)) := by
  refine Test.iff (P:=fun x => ∀ i j, position (a x) i = position (a x) j → i = j) ?_
    fun _ => Iff.rfl
  apply h.verts.all
  intro B u m b r t
  have z := h.via m r
  apply z.verts.all
  intro C v l c k q
  have lx := (z.via l k).point (i:=fun x => b (l x)) (t.via l k)
  have rx := (z.via l k).point (i:=c) q
  apply Test.imp _ (Test.sameIx (i:=fun x => b (l x)) (j:=c) (t.via l k) q)
  refine ((Test.eqQ lx.x rx.x).and ((Test.eqQ lx.y rx.y).and
    (Test.eqQ lx.z rx.z))).iff fun _ => ?_
  simp [position,spatial]

theorem through (h : readTable w a) (q : Ix w f) :
    System w fun x l => ∀ p, face (a x) (f x) p → l.atPt p = 0 := by
  refine System.iff (D:=fun x l => ∀ i, (a x).includes (f x) i →
    l.atPt (position (a x) i) = 0) ?_ ?_
  · apply System.all h.verts
    intro B v d i r t
    have s := h.via d r
    exact System.guard (s.uses (i:=i) (q.via d r) t) (System.zero (s.point (i:=i) t))
  intro x l
  exact ⟨by rintro z _ ⟨i,m,rfl⟩; exact z i m,fun z i m => z _ ⟨i,m,rfl⟩⟩

theorem awayT {p : A → ETR.Point} (h : readTable w a) (q : Ix w f) (b : XYZ w p) :
    Test w fun x => away (face (a x) (f x)) (p x) := by
  have m := h.through q
  refine (((m.and (System.negative b)).solve).or ((m.and (System.positive b)).solve)).iff ?_
  intro x
  constructor
  · rintro (⟨l,d,e⟩|⟨l,d,e⟩)
    · exact ⟨l,d,e.ne⟩
    exact ⟨l,d,e.ne'⟩
  rintro ⟨l,d,e⟩
  rcases lt_or_gt_of_ne e with z | z
  · exact .inl ⟨l,d,z⟩
  exact .inr ⟨l,d,z⟩

theorem planar (h : readTable w a) (q : Ix w f) :
    Test w fun x => ∃ l : Form, (∀ p, face (a x) (f x) p → l.atPt p = 0) ∧ ∃ p, l.atPt p ≠ 0 := by
  have test (p : ETR.Point) : Test w fun x => away (face (a x) (f x)) p :=
    h.awayT (p:=fun _ => p) q ⟨Fast.const _,Fast.const _,Fast.const _⟩
  exact ((test (0,0,0)).or ((test (1,0,0)).or ((test (0,1,0)).or (test (0,0,1))))).iff
    fun _ => (plane_iff _).symm

theorem across (h : readTable w a) (p : Ix w f) (q : Ix w g) :
    Test w fun x => Across (face (a x) (f x)) (face (a x) (g x)) := by
  refine (h.verts.some (d:=fun x i => (a x).includes (g x) i ∧
    away (face (a x) (f x)) ((a x).coordinates.get i)) ?_).iff ?_
  · intro B u m b r t
    have k := h.via m r
    exact (k.uses (i:=b) (q.via m r) t).and (k.awayT (p.via m r) (k.point (i:=b) t))
  intro x
  exact ⟨fun ⟨i,d,l,z,e⟩ => ⟨l,z,_,⟨i,d,rfl⟩,e⟩,
    by rintro ⟨l,z,_,⟨i,d,rfl⟩,e⟩; exact ⟨i,d,l,z,e⟩⟩

theorem convex (h : readTable w a) (p : Ix w f) (b : Ix w i) (c : Ix w j) :
    Test w fun x => ∃ l : Form, l.atPt (position (a x) (i x)) = 0 ∧
      l.atPt (position (a x) (j x)) = 0 ∧ ∀ k, (a x).includes (f x) k →
        k ≠ i x → k ≠ j x → 0 < l.atPt (position (a x) k) := by
  apply System.solve
  apply System.and (System.zero (h.point b))
  apply System.and (System.zero (h.point c))
  apply System.all h.verts
  intro B u m y r t
  have k := h.via m r
  have hy : Ix u y := t
  exact System.guard (k.uses (p.via m r) hy)
    (System.guard (Test.distinct hy (b.via m r)) (System.guard (Test.distinct hy (c.via m r))
    (System.positive (k.point hy))))

theorem supports (h : readTable w a) (p : Ix w f) (q : Ix w g) :
    Test w fun x => Supports (a x) (f x) (g x) := by
  apply System.solve
  apply System.and
  · apply System.all h.verts
    intro B u m b r t
    have k := h.via m r
    have hb : Ix u b := t
    have z := k.point hb
    exact System.guard (k.uses (p.via m r) hb) ((System.nonneg z).and
      (System.guard (k.uses (q.via m r) hb).not (System.positive z)))
  apply System.all h.verts
  intro B u m b r t
  have k := h.via m r
  exact System.guard (k.uses (i:=b) (q.via m r) t) (System.nonpos (k.point (i:=b) t))

end readTable

end
end VertexMachine.Check
