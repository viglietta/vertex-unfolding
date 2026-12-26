import VertexMachine.Nodes
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
variable {A B : Type} {w : A → Word} {u : B → Word} {f v : A → ℕ}
  {a : (x : A) → Indexed (f x) (v x)}
  {i j : (x : A) → Fin (v x)} {g h : (x : A) → Fin (f x)}

variable {b c : (x : A) → Node (f x) (v x)}

theorem edgeTime (s : Access w a) (p : Ix w i) (z : Tags w b) (t : Tags w c) :
    Bit w fun x => Hinge.arc (List.finRange (f x)) (a x).row (i x) (b x) (c x) := by
  apply nodeCase z (d:=fun x u => [Hinge.arc (List.finRange (f x)) (a x).row (i x) u (c x)])
  · intro B u l y e k
    apply nodeCase (b:=fun x => c (l x)) (t.via l e)
      (d:=fun x u => [Hinge.arc (List.finRange (f (l x))) (a (l x)).row (i (l x)) (.inl (y x)) u])
    · intro C v m d _ _
      exact Fast.const [false]
    · intro C v m d h q
      exact spokeT ((s.via l e).via m h) (extend (extend p l e) m h) (extend k m h) q
  · intro B u l y e k
    apply nodeCase (b:=fun x => c (l x)) (t.via l e)
      (d:=fun x u => [Hinge.arc (List.finRange (f (l x))) (a (l x)).row (i (l x)) (.inr (y x)) u])
    · intro C v m d h q
      exact spokeT ((s.via l e).via m h) (extend (extend p l e) m h) q (extend k m h)
    · intro C v m d _ _
      exact Fast.const [false]

theorem skipFace (p : Tags w b) (q : Ix w g) :
    Bit w fun x => decide (b x ≠ .inl (g x)) := by
  have t := sameCode (c:=fun x => tag (f x) (v x)) (a:=b) (b:=fun x => .inl (g x))
    (fun _ => tag_inj _ _) p (faceTag v q)
  exact (bneg t).change fun _ => by simp

variable {k o : (x : A) → Fin (f x)}

theorem crossingT (s : Access w a) (p : Ix w i) (q : Ix w g) (r : Ix w h)
    (d : Ix w k) (e : Ix w o) : Bit w fun x =>
      Hinge.crossingTest (List.finRange (f x)) (a x).row (List.finRange (v x))
        (i x) (g x) (h x) (k x) (o x) := by
  unfold Hinge.crossingTest
  apply searchTime (c:=fun x => tag (f x) (v x)) (fun _ => tag_inj _ _)
    (nodesT s) (a:=fun x => .inl (g x)) (b:=fun x => .inl (h x)) (faceTag _ q) (faceTag _ r)
  intro B u m y z l t b
  apply band (edgeTime (s.via m l) (extend p m l) (b:=y) (c:=z) t b)
  have t1 := skipFace (b:=y) t (extend d m l)
  have t2 := skipFace (b:=y) t (extend e m l)
  have t3 := skipFace (b:=z) b (extend d m l)
  have t4 := skipFace (b:=z) b (extend e m l)
  exact (band t1 (band t2 (band t3 t4))).change fun _ => by simp

end
end VertexMachine
