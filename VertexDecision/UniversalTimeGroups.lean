import VertexDecision.UniversalTimeTerms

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

theorem starT (s : Access w a) (k : Ix w i) :
    Indices w fun x => PolicyPrint.star (List.finRange (f x)) (a x).row (i x) := by
  unfold PolicyPrint.star
  apply Rows.filter (enum s.faces)
  intro B u t g e p
  exact inside ((s.via t e).atRow (i:=g) p) (extend k t e)

theorem eachT (s : Access w a)
    {c : (x : A) → Fin (v x) → Fin (f x) → Fin (f x) → Clause (Fin (f x)) (Fin (v x))}
    (step : ∀ {B : Type} {u : B → Word} (t : B → A) (i : ∀ x, Fin (v (t x)))
      (g h : ∀ x, Fin (f (t x))), Fast u (fun x => w (t x)) → Ix u i → Ix u g → Ix u h →
      ClauseTime u (reserveId (f ∘ t) (v ∘ t)) fun x => c (t x) (i x) (g x) (h x)) :
    ClauseTime w (reserveId f v) fun x => everyPair (List.finRange (f x)) (a x).row (c x) := by
  unfold everyPair
  apply allT (enum s.faces)
  intro B u t g e p
  have r := s.via t e
  have pg : Ix u g := p
  apply allT (r.atRow pg)
  intro C z j i k b
  have pi : Ix z i := b
  apply allT (starT (r.via j k) pi)
  intro D y n h o l
  exact step (t ∘ j ∘ n) _ _ h ((e.via j k).via n o) (extend pi n o)
    (extend (extend pg j k) n o) l

theorem locateT (s : Access w a) :
    ClauseTime w (reserveId f v) fun x => locate (List.finRange (f x)) (a x).row := by
  unfold locate
  apply eachT s
  intro B u t i g h e k p q
  have r := s.via t e
  exact ifTogetherT r k p q (samePointT (ptT r p k) (ptT r q k))

theorem pathsT (s : Access w a) :
    ClauseTime w (reserveId f v) fun x => paths (List.finRange (f x)) (a x).row (a x).root := by
  unfold paths
  apply allT (enum s.faces)
  intro B u t g e p
  have r := s.via t e
  have pg : Ix u g := p
  apply orT (boolT (matchIx pg r.root))
  apply someT (r.atRow pg)
  intro C z j i k b
  have pi : Ix z i := b
  apply someT (starT (r.via j k) pi)
  intro D y n h o l
  have r1 := (r.via j k).via n o
  have p1 := extend (extend pg j k) n o
  have q1 : Ix y h := l
  exact andT (ltT (depthT r1 q1) (depthT r1 p1)) (togetherT r1 (extend pi n o) q1 p1)

abbrev DecTime (w : A → Word) (p : A → Prop) [∀ x, Decidable (p x)] :=
  Bit w fun x => decide (p x)

theorem condT {p : A → Prop} [∀ x, Decidable (p x)]
    {c : (x : A) → Unit → Clause (Fin (f x)) (Fin (v x))}
    (b : DecTime w p) (t : ClauseTime w (reserveId f v) (fun x => c x ())) :
    ClauseTime w (reserveId f v) fun x => testIf (p x) (c x) := by
  refine (b.branch t (Fast.const [false,false,true])).change fun x => ?_
  simp only [testIf,decide_eq_true_eq]
  split <;> rfl

theorem bothTests {p q : A → Prop} [∀ x, Decidable (p x)] [∀ x, Decidable (q x)]
    (m : DecTime w p) (n : DecTime w q) : DecTime w fun x => p x ∧ q x :=
  (band m n).change fun x => by simp

theorem precedes (b : FastFrame w d) (k : Ix w i) (p : Ix w g) (q : Ix w h) :
    DecTime w fun x => (d x).around (i x) (g x) < (d x).around (i x) (h x) := by
  have pg := b.rank id g i (Fast.self _) p k
  have ph := b.rank id h i (Fast.self _) q k
  refine (ph.drop pg).sign.change fun x => ?_
  simp only [rep,List.drop_replicate,id_eq]
  cases h1 : (d x).around (i x) (h x) - (d x).around (i x) (g x) with
  | zero => simp [show ¬(d x).around (i x) (g x) < (d x).around (i x) (h x) by omega]
  | succ k => simp [List.replicate_succ, show (d x).around (i x) (g x) < (d x).around (i x) (h x) by omega]

theorem surfaceT (s : Access w a) (b : FastFrame w d) :
    ClauseTime w (reserveId f v) fun x => surface (List.finRange (f x)) (a x).row (d x) := by
  unfold surface
  apply eachT s
  intro B u t i g h e k p q
  have r := s.via t e
  apply allT (starT r k)
  intro C z j l n m
  have pl : Ix z l := m
  apply allT (starT (r.via j n) (extend k j n))
  intro D y o a1 v1 f1
  have s2 := (r.via j n).via o v1
  have b2 := ((b.via t e).via j n).via o v1
  have k2 := extend (extend k j n) o v1
  have p2 := extend (extend p j n) o v1
  have q2 := extend (extend q j n) o v1
  have l2 := extend pl o v1
  have u2 : Ix y a1 := f1
  apply condT
  · exact bothTests (precedes b2 k2 p2 l2) (bothTests (precedes b2 k2 l2 q2) (precedes b2 k2 q2 u2))
  exact ifTogetherT s2 k2 p2 q2 (ifTogetherT s2 k2 l2 u2 (togetherT s2 k2 p2 l2))

theorem fansT (s : Access w a) (b : FastFrame w d) :
    ClauseTime w (reserveId f v) fun x => fans (List.finRange (f x)) (a x).row (d x) := by
  unfold fans
  apply eachT s
  intro B u t i g h e k p q
  have r := s.via t e
  apply allT (starT r k)
  intro C z j l n m
  have pl : Ix z l := m
  have s2 := r.via j n
  have b2 := (b.via t e).via j n
  have k2 := extend k j n
  have p2 := extend p j n
  have q2 := extend q j n
  apply condT
  · exact bothTests (precedes b2 k2 p2 q2) (precedes b2 k2 q2 pl)
  exact ifTogetherT s2 k2 p2 q2 (ifTogetherT s2 k2 p2 pl (ccwT
    (directionT s2 b2 p2 k2) (directionT s2 b2 q2 k2) (directionT s2 b2 pl k2)))

end
end VertexMachine.Universal

