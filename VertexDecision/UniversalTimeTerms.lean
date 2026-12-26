import VertexDecision.UniversalTimeBase
import VertexDecision.FrameInvariant

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR Variants PolicyPrint

namespace VertexMachine.Universal
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {f v : A → ℕ}
  {a : (x : A) → Indexed (f x) (v x)}
  {i j : (x : A) → Fin (v x)} {g h l : (x : A) → Fin (f x)}

variable {d : (x : A) → Frame (Fin (f x)) (Fin (v x))}

structure FastFrame (w : A → Word) {f v : A → ℕ} (d : (x : A) → Frame (Fin (f x)) (Fin (v x))) : Prop where
  start : ∀ {B : Type} {u : B → Word} (t : B → A) (g : (x : B) → Fin (f (t x))),
    Fast u (fun x => w (t x)) → Ix u g → Ix u fun x => ((d (t x)).triple (g x)).1
  ports : ∀ {B : Type} {u : B → Word} (t : B → A) (g : (x : B) → Fin (f (t x)))
    (i : (x : B) → Fin (v (t x))), Fast u (fun x => w (t x)) → Ix u g → Ix u i →
      (Ix u fun x => ((d (t x)).nextTo (g x) (i x)).1) ∧
       Ix u fun x => ((d (t x)).nextTo (g x) (i x)).2
  rank : ∀ {B : Type} {u : B → Word} (t : B → A) (g : (x : B) → Fin (f (t x)))
    (i : (x : B) → Fin (v (t x))), Fast u (fun x => w (t x)) → Ix u g → Ix u i →
      Len u fun x => (d (t x)).around (i x) (g x)
  match_start : ∀ x g, ((d x).triple g).2 = (d x).nextTo g ((d x).triple g).1

theorem FastFrame.via (a : FastFrame w d) (t : B → A) (e : Fast u fun x => w (t x)) :
    FastFrame u fun x => d (t x) :=
  ⟨fun j g l p => a.start (t ∘ j) g (e.via j l) p,
   fun j g i l p k => a.ports (t ∘ j) g i (e.via j l) p k,
   fun j g i l p k => a.rank (t ∘ j) g i (e.via j l) p k,
   fun x g => a.match_start (t x) g⟩

theorem codeT (s : Access w a) (p : Ix w g) (k : Ix w i) :
    ExprTime w (reserveId f v) fun x => PolicyPrint.code (g x) (i x) := by
  unfold PolicyPrint.code
  apply varT
  exact (totalBase s).add (k.add (s.verts.mul p))

theorem depthT (s : Access w a) (p : Ix w g) :
    ExprTime w (reserveId f v) fun x => depth (g x) := by
  unfold depth
  apply varT
  exact (totalBase s).add ((s.faces.mul s.verts).add p)

abbrev Vec (f v : A → ℕ) := (x : A) → PolicyPrint.Vector (Fin (f x)) (Fin (v x))
abbrev TimeV (w : A → Word) {f v : A → ℕ} (b : Vec f v) :=
  (ExprTime w (reserveId f v) fun x => (b x).1) ∧ ExprTime w (reserveId f v) fun x => (b x).2

variable {r t z : Vec f v} {c : ∀ x, Clause (Fin (f x)) (Fin (v x))}

theorem ptT (s : Access w a) (p : Ix w g) (k : Ix w i) :
    TimeV w fun x => pt (g x) (i x) := by
  constructor
  · exact xyT s p k false
  · exact xyT s p k true

theorem minusT (b : TimeV w r) (m : TimeV w t) :
    TimeV w fun x => PolicyPrint.sub (r x) (t x) :=
  ⟨subT b.1 m.1,subT b.2 m.2⟩

theorem plusT (b : TimeV w r) (m : TimeV w t) :
    TimeV w fun x => PolicyPrint.add (r x) (t x) :=
  ⟨addT b.1 m.1,addT b.2 m.2⟩

theorem detT (b : TimeV w r) (m : TimeV w t) :
    ExprTime w (reserveId f v) fun x => PolicyPrint.det (r x) (t x) :=
  subT (mulT b.1 m.2) (mulT b.2 m.1)

theorem directionT (s : Access w a) (b : FastFrame w d) (p : Ix w g) (k : Ix w i) :
    TimeV w fun x => PolicyPrint.direction (d x) (i x) (g x) := by
  obtain ⟨l,m⟩ := b.ports id g i (Fast.self _) p k
  exact plusT (minusT (ptT s p l) (ptT s p k)) (minusT (ptT s p m) (ptT s p k))

theorem orientedT (s : Access w a) (b : FastFrame w d) (p : Ix w g) :
    ClauseTime w (reserveId f v) fun x => oriented (d x) (g x) := by
  have k := b.start id g (Fast.self _) p
  obtain ⟨l,m⟩ := b.ports id g (fun x => ((d x).triple (g x)).1) (Fast.self _) p k
  have e (x : A) : (d x).nextTo (g x) ((d x).triple (g x)).1 = ((d x).triple (g x)).2 :=
    (b.match_start x (g x)).symm
  have j : Ix w (fun x => ((d x).triple (g x)).2.1) :=
    Fast.change l (fun x => by simp only [id_eq,e])
  have o : Ix w (fun x => ((d x).triple (g x)).2.2) :=
    Fast.change m (fun x => by simp only [id_eq,e])
  exact ltT (intT (i:=fun _ => 0) (Fast.const _))
    (detT (minusT (ptT s p j) (ptT s p k)) (minusT (ptT s p o) (ptT s p k)))

theorem togetherT (s : Access w a) (k : Ix w i) (p : Ix w g) (q : Ix w h) :
    ClauseTime w (reserveId f v) fun x => together (i x) (g x) (h x) :=
  eqT (codeT s p k) (codeT s q k)

theorem ifTogetherT (s : Access w a) (k : Ix w i) (p : Ix w g) (q : Ix w h)
    (z : ClauseTime w (reserveId f v) c) :
    ClauseTime w (reserveId f v) fun x => ifTogether (i x) (g x) (h x) (c x) :=
  orT (ltT (codeT s p k) (codeT s q k)) (orT (ltT (codeT s q k) (codeT s p k)) z)

theorem samePointT (b : TimeV w r) (m : TimeV w t) :
    ClauseTime w (reserveId f v) fun x => samePoint (r x) (t x) :=
  andT (eqT b.1 m.1) (eqT b.2 m.2)

theorem ifSameT (b : TimeV w r) (m : TimeV w t) (z : ClauseTime w (reserveId f v) c) :
    ClauseTime w (reserveId f v) fun x => ifSame (r x) (t x) (c x) :=
  orT (ltT b.1 m.1) (orT (ltT m.1 b.1) (orT (ltT b.2 m.2) (orT (ltT m.2 b.2) z)))

theorem ccwT (b : TimeV w r) (m : TimeV w t) (o : TimeV w z) :
    ClauseTime w (reserveId f v) fun x => ccw (r x) (t x) (z x) := by
  have zero : ExprTime w (reserveId f v) fun _ => .int 0 := intT (i:=fun _ => 0) (Fast.const _)
  have l := ltT zero (detT b m)
  have k := ltT zero (detT m o)
  exact orT (andT l k) (andT (orT l k) (ltT zero (detT o b)))

theorem ifTurnsT (b : TimeV w r) (m : TimeV w t) (o : TimeV w z)
    (q : ClauseTime w (reserveId f v) c) :
    ClauseTime w (reserveId f v) fun x => ifTurns (r x) (t x) (z x) (c x) := by
  have zero : ExprTime w (reserveId f v) fun _ => .int 0 := intT (i:=fun _ => 0) (Fast.const _)
  have l := leT (detT b m) zero
  have k := leT (detT m o) zero
  exact orT (orT (andT l k) (andT (orT l k) (leT (detT o b) zero))) q

end
end VertexMachine.Universal

