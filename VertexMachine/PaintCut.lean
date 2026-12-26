import VertexMachine.PaintSwitch
import VertexMachine.PaintFold
open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision Cap Cap.Patch Cap.Patch.Select
namespace VertexMachine.Paint
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
open Board (sum prod Small)
open Param (XY constant)
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)} {r : (x : A) → List (Y x)} {m n : A → ℕ}
  {V T P I J : A → Type}
  {v : ∀ x, V x → Word} {t : ∀ x, T x → Word} {p : ∀ x, P x → Word}
  {e : ∀ x, I x → Word} {f : ∀ x, J x → Word}
  {q : ∀ x, Recipe (V x) (T x) (P x) (I x) (m x)} {h : ∀ x, Header (V x) (T x) (P x)}
variable {a b g : A → ℚ} {z : A → Select.Input} {xs : A → List ℚ}
  {s : A → Script} {k : A → Cut}

def cut (k : Cut) := pairWords (rep k.n) (key k.i)
def script (s : Script) := pairWords (cut s.side) (pairWords (cut s.toward)
  (pairWords (cut s.u) (pairWords (cut s.v) (pairWords (cut s.w)
    (pairWords (cut s.x) (pairWords (cut s.y) (cut s.z)))))))
def input (z : Select.Input) :=
  pairWords (ratWord z.a) (pairWords (ratWord z.b) (pairWords (ratWord z.c) [z.mixed]))

abbrev CutT (w : A → Word) (k : A → Cut) := Fast w fun x => cut (k x)
abbrev ScriptT (w : A → Word) (s : A → Script) := Fast w fun x => script (s x)
abbrev InputT (w : A → Word) (z : A → Select.Input) := Fast w fun x => input (z x)
abbrev RList (w : A → Word) (l : A → List ℚ) := Rows w l (fun _ => ratWord)

theorem pushQ (a : Qval w b) (h : RList w xs) : RList w (fun x => b x :: xs x) := a.pair h

theorem cutQ (p : CutT w k) : Qval w (fun x => (k x).q) :=
  divQ (addQ (Param.castQ (right p)) (constant 1)) (addQ (Param.castQ (left p)) (constant 1))
theorem lerpT (h : Qval w a) (l : Qval w b) (p : CutT w k) :
    Qval w (fun x => lerp (a x) (b x) (k x)) :=
  addQ (mulQ (subQ (constant 1) (cutQ p)) h) (mulQ (cutQ p) l)

theorem freshT (h : Qval w a) (l : Qval w b) (t : RList w xs) :
    CutT w (fun x => fresh (a x) (b x) (xs x)) := by
  have y := (Rows.size t).add (Len.const 1)
  apply Fast.pair y
  apply Print.chooseCode (z:=fun x => (0 : Fin ((xs x).length+1)))
    (p:=fun x i => decide (lerp (a x) (b x) ⟨_,i⟩ ∉ xs x)) (enum y) (Fast.const [])
  intro B u j i e d
  have ct : CutT u (fun x => ⟨_,i x⟩) := (y.via j e).pair d
  have r := lerpT (h.via j e) (l.via j e) ct
  have z := Rows.member (Rows.via t j e) (fun _ => Print.ratInj) _ r
  apply (bneg z).change
  intro x; simp

theorem extraction {o : ∀ x, I x → Bool} (a : RecipeTime w v t p e q) (r : Len w n)
    (b : Lookup w e (fun x i => [o x i])) :
    Lookup w e (fun x i => input ((q x).extract (n x) (o x) i)) := by
  intro B u j i l d
  have z := a.triangle j i l d
  have y := atXT (a.via j l) (r.via j l)
  have s := y.get (liftHigh (v:=fun x => v (j x)) (left z))
  have t := y.get (liftHigh (v:=fun x => v (j x)) (left (right z)))
  have g := y.get (right (right z))
  have f := b j i l d
  have leftBit : Bit u (fun x => ((q (j x)).tri (i x)).c.isLeft) := by
    apply (bneg (right (right z)).sign).change
    intro x
    dsimp only
    cases ((q (j x)).tri (i x)).c <;> rfl
  exact (branchQ f t s).pair ((branchQ f s t).pair (g.pair leftBit))

theorem reservedT (a : RecipeTime w v t p e q) (r : Len w n) :
    RList w (fun x => (q x).reserved (n x)) := by
  apply Source.append
  · apply Rows.map (f:=fun x i => ((q x).centers (n x) i).1) a.tiles
    intro B u j i h g
    exact (centersT (a.via j h) (r.via j h) g).x
  · apply Rows.map (f:=fun x i => ((q x).low i).1) a.corners
    intro B u j i h g
    exact (xyIn (a.low j i h g)).x

end
end VertexMachine.Paint
