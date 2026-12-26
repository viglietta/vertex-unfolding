import VertexMachine.Cross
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

open Hinge
abbrev varId (f v : A → ℕ) (x : A) (t : Labels (Fin (f x)) (Fin (v x))) :=
  (Hinge.index (f x) (v x) t).val

theorem markT (s : Access w a) (p : Ix w i) (q : Ix w g) (r : Ix w h) :
    ExprTime w (varId f v) fun x => mark (i x) (g x) (h x) := by
  unfold mark
  apply varT
  exact (allVars s).add ((r.add (s.faces.mul q)).add ((s.faces.mul s.faces).mul p))

theorem tieT (s : Access w a) (p : Ix w i) (q : Ix w g) (r : Ix w h) :
    ClauseTime w (varId f v) fun x => tie (g x) (h x) (i x) := by
  have z : ExprTime w (varId f v) fun _ => .int 0 := Fast.const [false,true,false,true,false,false]
  exact andT (eqT (xyT s q p false) (xyT s r p false))
    (andT (eqT (xyT s q p true) (xyT s r p true))
      (orT (ltT z (markT s p q r)) (ltT z (markT s p r q))))

theorem branchT (s : Access w a) (p : Ix w g) (q : Ix w h) :
    ClauseTime w (varId f v) fun x =>
      branch (((a x).row (g x)).filter fun i => decide (i ∈ (a x).row (h x))) (h x) (g x) := by
  unfold branch
  apply andT
  · exact ltT (rankT s q) (rankT s p)
  apply someT (common (s.atRow p) (s.atRow q))
  intro B u t i e k
  exact tieT (s.via t e) (i:=i) k (extend q t e) (extend p t e)

theorem rootedT (s : Access w a) :
    ClauseTime w (varId f v) fun x =>
      rooted (List.finRange (f x)) (a x).row (a x).root := by
  unfold rooted
  apply allT (enum s.faces)
  intro B u t g e p
  have r := s.via t e
  have pg : Ix u g := p
  apply orT (boolT (matchIx pg r.root))
  apply someT (enum r.faces)
  intro C z l h d q
  exact branchT (r.via l d) (extend pg l d) (h:=h) q

def byLink {f v : ℕ} (p : Indexed f v) :=
  crossingTest (List.finRange f) p.row (List.finRange v)

theorem blockT (s : Access w a) (p : Ix w i) (q : Ix w g) (r : Ix w h)
    {k o : (x : A) → Fin (f x)} (d : Ix w k) (e : Ix w o) :
    ClauseTime w (varId f v) fun x =>
      block (byLink (a x)) (i x) (g x) (h x) (k x) (o x) := by
  have z : ExprTime w (varId f v) fun _ => .int 0 := Fast.const [false,true,false,true,false,false]
  unfold block
  apply orT
  · apply boolT
    have c := crossingT s p q r d e
    refine (bor (matchIx q d) (bor (matchIx q e) (bor (matchIx r d)
      (bor (matchIx r e) c)))).change fun _ => ?_
    simp
    rfl
  exact orT (leT (markT s p q r) z) (leT (markT s p d e) z)

theorem checksT (s : Access w a) :
    ClauseTime w (varId f v) fun x => checks (List.finRange (f x)) (a x).row (byLink (a x)) := by
  unfold checks
  apply allT (enum s.faces)
  intro B u t g e p
  have s1 := s.via t e
  have pg : Ix u g := p
  apply allT (s1.atRow pg)
  intro C y j1 i e1 p1
  have s2 := s1.via j1 e1
  have pi : Ix y i := p1
  apply allT (enum s2.faces)
  intro D z j2 h e2 p2
  have s3 := s2.via j2 e2
  have ph : Ix z h := p2
  apply allT (enum s3.faces)
  intro E v1 j3 k e3 p3
  have s4 := s3.via j3 e3
  have pk : Ix v1 k := p3
  apply allT (enum s4.faces)
  intro F v2 j4 o e4 p4
  exact blockT (s4.via j4 e4)
    (extend (extend (extend pi j2 e2) j3 e3) j4 e4)
    (extend (extend (extend (extend pg j1 e1) j2 e2) j3 e3) j4 e4)
    (extend (extend ph j3 e3) j4 e4) (extend pk j4 e4) (o:=o) p4

end
end VertexMachine
