import VertexDecision.UniversalTimeContacts

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR ContactOptions.Printer

namespace VertexMachine.Universal
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {f v : A → ℕ}
  {a : (x : A) → Indexed (f x) (v x)}
  {i j : (x : A) → Fin (v x)} {g h l : (x : A) → Fin (f x)}

theorem verticesT (s : Access w a) :
    ClauseTime w (coord f v) fun x => vertices (List.finRange (f x)) (a x).row := by
  unfold vertices
  apply allT (enum s.faces)
  intro B u t g e p
  have r := s.via t e
  have pg : Ix u g := p
  apply allT (r.atRow pg)
  intro C z j i h k
  have m := r.via j h
  have pi : Ix z i := k
  exact andT (boolT (nonemptyT (othersT m (extend pg j h) pi)))
    (vertexT m (extend pg j h) pi)

theorem pinPairT (s : Access w a) (p : Ix w g) (q : Ix w h) :
    ClauseTime w (coord f v) fun x =>
      someOf (ContactOptions.Printer.common (a x).row (g x) (h x)) fun k =>
        .and (ContactOptions.Printer.equal (g x) (h x) k)
          (.and (slot (a x).row (.inr (.inr (g x,h x,k))))
            (slot (a x).row (.inr (.inr (h x,g x,k))))) := by
  apply someT (VertexMachine.common (s.atRow p) (s.atRow q))
  intro B u t i e k
  have r := s.via t e
  have pi : Ix u i := k
  exact andT (equalT r (extend p t e) (extend q t e) pi)
    (andT (wedgeT r (extend p t e) (extend q t e) pi)
      (wedgeT r (extend q t e) (extend p t e) pi))

theorem pinsT (s : Access w a) :
    ClauseTime w (coord f v) fun x => pins (List.finRange (f x)) (a x).row := by
  unfold pins
  apply allT (enum s.faces)
  intro B u t g e p
  have r := s.via t e
  have pg : Ix u g := p
  apply allT (enum r.faces)
  intro C z j h k l
  have m := r.via j k
  have ph : Ix z h := l
  have d := extend pg j k
  exact orT (boolT (matchIx d ph)) (orT (pairT m d ph) (pinPairT m d ph))

theorem edgeT (s : Access w a) (p : Ix w g) (q : Ix w h) :
    ClauseTime w (coord f v) fun x =>
      someOf (ContactOptions.Printer.common (a x).row (g x) (h x))
        (ContactOptions.Printer.equal (g x) (h x)) := by
  apply someT (VertexMachine.common (s.atRow p) (s.atRow q))
  intro B u t i e k
  exact equalT (s.via t e) (extend p t e) (extend q t e) (i:=i) k

theorem arrowsT (s : Access w a) (q : Ix w h) :
    ClauseTime w (coord f v) fun x => arrows (List.finRange (f x)) (a x).row (h x) := by
  unfold arrows
  apply andT
  · apply allT (enum s.faces)
    intro B u t g e p
    have r := s.via t e
    have pg : Ix u g := p
    apply orT (boolT (matchIx pg (extend q t e)))
    apply someT (enum r.faces)
    intro C z j l k m
    exact yesT (r.via j k) (extend pg j k) (h:=l) m
  apply andT
  · apply allT (enum s.faces)
    intro B u t g e p
    have r := s.via t e
    have pg : Ix u g := p
    apply allT (enum r.faces)
    intro C z j l k m
    have a1 := r.via j k
    have a2 := extend pg j k
    have a3 : Ix z l := m
    exact orT (noT a1 a2 a3) (andT (boolT (diffIx a2 (extend (extend q t e) j k)))
      (andT (ltT (heightT a1 a3) (heightT a1 a2)) (edgeT a1 a2 a3)))
  apply andT
  · apply allT (enum s.faces)
    intro B u t g e p
    have r := s.via t e
    have pg : Ix u g := p
    apply allT (enum r.faces)
    intro C z j l k m
    have a1 := r.via j k
    have a2 := extend pg j k
    have a3 : Ix z l := m
    apply allT (enum a1.faces)
    intro D y n o b d
    have a4 := a1.via n b
    have a5 := extend a2 n b
    have a6 := extend a3 n b
    have a7 : Ix y o := d
    exact orT (noT a4 a5 a6) (orT (noT a4 a5 a7) (boolT (matchIx a6 a7)))
  · apply allT (enum s.faces)
    intro B u t g e p
    have r := s.via t e
    have pg : Ix u g := p
    apply allT (enum r.faces)
    intro C z j l k m
    have a1 := r.via j k
    have a2 := extend pg j k
    have a3 : Ix z l := m
    exact orT (boolT (matchIx a2 a3)) (orT (yesT a1 a2 a3)
      (orT (yesT a1 a3 a2) (pairT a1 a2 a3)))

theorem contactT (s : Access w a) (points tree : Bool) :
    ClauseTime w (coord f v) fun x =>
      ContactOptions.Printer.build (List.finRange (f x)) (a x).row
        (a x).coord (a x).root points tree := by
  unfold ContactOptions.Printer.build extra
  apply andT
  · exact (basicT s).change fun x => (mapped (coord f v x) Sum.inl (basic (a x))).symm
  apply andT (verticesT s)
  apply andT (orT (boolT (b:=fun _ => !points) (Fast.const _)) (pinsT s))
  apply orT (boolT (b:=fun _ => !tree) (Fast.const _))
  apply someT (enum s.faces)
  intro B u t g e p
  exact arrowsT (s.via t e) (h:=g) p

theorem mappedContactT (s : Access w a) (points tree : Bool) :
    ClauseTime w (reserveId f v) fun x =>
      (ContactOptions.Printer.build (List.finRange (f x)) (a x).row
        (a x).coord (a x).root points tree).mapVars Sum.inl := by
  refine (contactT s points tree).change fun x => ?_
  rw [mapped]
  rfl

end
end VertexMachine.Universal

