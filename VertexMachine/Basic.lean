import VertexMachine.Labels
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

theorem extend (p : Ix w i) (t : B → A) (e : Fast u (fun x => w (t x))) :
    Ix u (fun x => i (t x)) := p.via t e

theorem linesT (s : Access w a) (p : Ix w g) (q : Ix w h) :
    ClauseTime w (rule f v) fun x => lines ((a x).row (g x)) ((a x).row (h x)) (g x) (h x) := by
  unfold lines
  dsimp only
  apply andT
  · have b := lineT s p q 0
    have c := lineT s p q 1
    exact ltT (intT (i:=fun _ => 0) (Fast.const _)) (addT (mulT b b) (mulT c c))
  apply orT
  · apply allT (s.atRow p)
    intro B u t i e k
    exact eqT (rayT (s.via t e) (extend p t e) (extend q t e) (extend p t e) (i:=i) k)
      (lineT (s.via t e) (extend p t e) (extend q t e) 2)
  apply orT
  · apply allT (s.atRow q)
    intro B u t i e k
    exact eqT (rayT (s.via t e) (extend p t e) (extend q t e) (extend q t e) (i:=i) k)
      (lineT (s.via t e) (extend p t e) (extend q t e) 2)
  apply andT
  · apply allT (s.atRow p)
    intro B u t i e k
    exact leT (rayT (s.via t e) (extend p t e) (extend q t e) (extend p t e) (i:=i) k)
      (lineT (s.via t e) (extend p t e) (extend q t e) 2)
  · apply allT (s.atRow q)
    intro B u t i e k
    exact leT (lineT (s.via t e) (extend p t e) (extend q t e) 2)
      (rayT (s.via t e) (extend p t e) (extend q t e) (extend q t e) (i:=i) k)

theorem parentT (s : Access w a) (p : Ix w g) (q : Ix w h) :
    ClauseTime w (rule f v) fun x =>
      parent (((a x).row (g x)).filter fun i => decide (i ∈ (a x).row (h x))) (h x) (g x) := by
  unfold parent
  apply andT (ltT (rankT s q) (rankT s p))
  apply someT (common (s.atRow p) (s.atRow q))
  intro B u t i e k
  have v1 := xyT (s.via t e) (extend p t e) (i:=i) k
  have v2 := xyT (s.via t e) (extend q t e) (i:=i) k
  exact andT (eqT (v1 false) (v2 false)) (eqT (v1 true) (v2 true))

theorem sidesT (s : Access w a) (p : Ix w g) :
    ClauseTime w (rule f v) fun x =>
      allOf ((a x).row (g x)) fun i => allOf ((a x).row (g x)) fun j =>
        rigid (a x).coord (g x) i j := by
  apply allT (s.atRow p)
  intro B u t i e k
  apply allT ((s.via t e).atRow (extend p t e))
  intro C z l j d m
  exact rigidT ((s.via t e).via l d) (extend (extend p t e) l d)
    (extend (i:=i) k l d) (j:=j) m

def basic {m n : ℕ} (p : Indexed m n) := compile (List.finRange m) p.row p.coord p.root

theorem basicT (s : Access w a) :
    ClauseTime w (rule f v) fun x => basic (a x) := by
  unfold basic compile
  apply allT (enum s.faces)
  intro B u t g e p
  have r := s.via t e
  have pg : Ix u g := p
  apply andT (sidesT r pg)
  apply andT
  · apply allT (enum r.faces)
    intro C z l h d q
    have y : Ix z h := q
    have b := matchIx (extend pg l d) y
    have c := linesT (r.via l d) (extend pg l d) y
    refine (b.branch (Fast.const [false,false,true]) c).change fun x => ?_
    dsimp only
    split <;> simp_all only [decide_eq_true_eq,ite_true,ite_false] <;> rfl
  · apply orT (boolT (matchIx pg r.root))
    apply someT (enum r.faces)
    intro C z l h d q
    exact parentT (r.via l d) (extend pg l d) (h:=h) q

end
end VertexMachine
