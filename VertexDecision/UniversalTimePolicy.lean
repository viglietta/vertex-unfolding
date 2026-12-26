import VertexDecision.UniversalTimeGroups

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

theorem branchT {n : (x : A) → Fin (f x)} (s : Access w a) (b : FastFrame w d)
    (k : Ix w i) (m : Ix w j) (p : Ix w g) (q : Ix w h) (r : Ix w l) (o : Ix w n) :
    ClauseTime w (reserveId f v) fun x => PolicyPrint.branch (d x)
      (i x) (j x) (g x) (h x) (l x) (n x) := by
  unfold PolicyPrint.branch
  apply condT
  · exact bothTests (diffIx p r) (bothTests (diffIx p q) (bothTests (diffIx p o)
      (bothTests (diffIx r q) (bothTests (diffIx r o) (diffIx q o)))))
  apply ifTogetherT s k p q
  apply ifTogetherT s m r o
  apply ifSameT (ptT s p k) (ptT s r m)
  apply ifTurnsT (directionT s b p k) (directionT s b r m) (directionT s b q k)
  apply ifTurnsT (directionT s b p k) (directionT s b q k) (directionT s b o m)
  exact andT (boolT (matchIx k m)) (togetherT s k p r)

theorem planeT (s : Access w a) (b : FastFrame w d) :
    ClauseTime w (reserveId f v) fun x => PolicyPrint.plane (List.finRange (f x)) (a x).row (d x) := by
  unfold PolicyPrint.plane
  apply eachT s
  intro B u t i g h e k p q
  have r := s.via t e
  apply eachT r
  intro C y z j l n w1 m d1 d2
  exact branchT (r.via z w1) ((b.via t e).via z w1) (extend k z w1) m
    (extend p z w1) (extend q z w1) d1 d2

theorem testsT (s : Access w a) (b : FastFrame w d) (p : Policy) :
    ClauseTime w (reserveId f v) fun x =>
      localTests (List.finRange (f x)) (a x).row (d x) (a x).root p := by
  unfold localTests
  apply andT (locateT s)
  apply andT (pathsT s)
  apply andT
  · apply condT (Fast.const _)
    apply allT (enum s.faces)
    intro B u t g e k
    exact orientedT (s.via t e) (b.via t e) (g:=g) k
  apply andT
  · apply condT (Fast.const _)
    exact surfaceT s b
  apply andT
  · apply condT (Fast.const _)
    exact fansT s b
  apply condT (Fast.const _)
  exact planeT s b

theorem printT (s : Access w a) (b : FastFrame w d) (p : Policy) :
    Fast w fun x => PolicyPrint.print (a x) (d x) p := by
  have z := andT (mappedContactT s p.points p.tree) (testsT s b p.canonical)
  refine ((totalSlots s).code.cat z).change fun x => ?_
  rw [PolicyPrint.print,encode,numbered,Binary.sentence,renamed]
  rfl

end
end VertexMachine.Universal

