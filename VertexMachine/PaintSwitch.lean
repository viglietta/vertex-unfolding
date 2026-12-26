import VertexMachine.PaintHeader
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

theorem planeT (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h) (r : Len w n) :
    Lookup w (fun x => corner (v x) (t x) (p x))
      (fun x i => plane ((h x).uv (q x) (n x) i) ((h x).level i)) := by
  apply cornerCases
  · intro B u j i s l
    exact (b.origin j i s l).pair (b.height.via j s)
  · intro B u j i k s l y
    exact (xyOut (miniT (a.via j s) (b.via j s) (r.via j s) l y)).pair ((topT b).via j s)
  · intro d B u j i k s l y
    have z := slotT (a.via j s) (b.via j s) (r.via j s) d l y
    cases d <;> exact z

theorem locationT (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h) (r : Len w n) :
    Lookup w (fun x => corner (v x) (t x) (p x))
      (fun x i => Print.xyz ((h x).location (q x) (n x) i)) := by
  intro B u j i s l
  have y := planeT a b r j i s l
  have pt := xyIn (left y)
  exact pt.x.pair ((mulQ (b.delta.via j s) pt.y).pair (right y))

theorem uvT (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h) (r : Len w n)
    ⦃i : ∀ x, Corner (V x) (T x) (P x)⦄
    (s : Fast w fun x => corner (v x) (t x) (p x) (i x)) :
    Qval w (fun x => ((h x).uv (q x) (n x) (i x)).1) :=
  (xyIn (left ((planeT a b r).get s))).x

theorem liftHigh {i : ∀ x, High (T x) (P x)}
    (s : Fast w (fun x => high (t x) (p x) (i x))) :
    Fast w (fun x => corner (v x) (t x) (p x) (.inr (i x))) :=
  (Fast.const [true]).cat s

theorem switchesT (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h) (r : Len w n) :
    Lookup w e (fun x i => [(h x).switches (q x) (n x) i]) := by
  intro B u j i s l
  have d := a.triangle j i s l
  have y := uvT (a.via j s) (b.via j s) (r.via j s)
  have x := y (liftHigh (v:=fun x => v (j x)) (left d))
  have z := y (liftHigh (v:=fun x => v (j x)) (left (right d)))
  have c := y (right (right d))
  exact Param.less (absQ (subQ x c)) (absQ (subQ z c))

theorem atXT (a : RecipeTime w v t p e q) (r : Len w n) :
    Lookup w (fun x => corner (v x) (t x) (p x))
      (fun x i => ratWord ((q x).atX (n x) i)) := by
  apply cornerCases
  · intro B u j i s l
    exact (xyIn (a.low j i s l)).x
  · intro B u j i k s l y
    exact (centersT (a.via j s) (r.via j s) l).x
  · intro d B u j i k s l y
    have z := (xyIn ((a.via j s).low.get (a.shaft d j i s l))).x
    cases d <;> exact z


end
end VertexMachine.Paint
