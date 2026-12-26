import VertexMachine.PaintPlane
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

variable {i : ∀ x, T x} {j : ∀ x, P x} {k : A → Fin 3}

theorem centersT (a : RecipeTime w v t p e q) (r : Len w n)
    (g : Fast w (fun x => t x (i x))) :
    XY w (fun x => (q x).centers (n x) (i x)) := by
  have low (k : Fin 3) := xyIn (a.low.get ((a.base k).get g))
  exact chooseCenterT r a.count (i:=fun x => (q x).rank (i x)) (a.rank.get g)
    (low 0) (low 1) (low 2)

theorem miniT (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h) (r : Len w n)
    (g : Fast w (fun x => t x (i x))) (l : Small w k) :
    XY w (fun x => (h x).mini (q x) (n x) (k x,i x)) := by
  have c := centersT a r g
  have y : Fast w (fun x => v x ((q x).base (k x+2,i x))) :=
    l (fun z x => v x ((q x).base (z+2,i x))) (fun z => (a.base (z+2)).get g)
  exact addXY c (smulXY b.nu (subXY c (xyIn (b.origin.get y))))

theorem notchT (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h) (r : Len w n)
    (s : Bool) (g : Fast w (fun x => p x (j x))) :
    XY w (fun x => (h x).notch (q x) (n x) s (j x)) := by
  have d := (b.keys s).get g
  have y := miniT a b r (i:=fun x => ((h x).key s (j x)).2)
    (k:=fun x => ((h x).key s (j x)).1) (right d) (Small.fin (left d))
  have u (i : Bool) := (fitT ((b.walls s).get g) s i b.step b.rate).1
  exact addXY (smulXY (subQ (constant 1) b.nu)
    (smulXY (constant (2:ℚ)⁻¹) (addXY (u false) (u true)))) (smulXY b.nu y)

theorem topT (b : HeaderTime w v t p h) : Qval w (fun x => (h x).top) :=
  addQ b.height (mulQ b.step (addQ (constant 1) b.rate))

def plane (z : Select.Point) (k : ℚ) : Word := pairWords (xy z) (ratWord k)

theorem slotT (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h) (r : Len w n)
    (s : Bool) (g : Fast w (fun x => p x (j x))) (l : Small w k) :
    Fast w (fun x => plane ((h x).slotXY (q x) (n x) s (j x) (k x))
      ((h x).slotZ s (j x) (k x))) := by
  apply l (fun d x => plane ((h x).slotXY (q x) (n x) s (j x) d) ((h x).slotZ s (j x) d))
  intro d
  have y (i : Bool) := fitT ((b.walls s).get g) s i b.step b.rate
  rcases (by decide : ∀ d : Fin 3, d=0 ∨ d=1 ∨ d=2) d with rfl|rfl|rfl
  · exact (xyOut (y false).1).pair (subQ b.height (y false).2)
  · exact (xyOut (notchT a b r s g)).pair (topT b)
  · exact (xyOut (y true).1).pair (subQ b.height (y true).2)

theorem cornerCases {g : ∀ x, Corner (V x) (T x) (P x) → Word}
    (orig : Lookup w v (fun x i => g x (.inl i)))
    (tile : ∀ ⦃B : Type⦄ ⦃u : B → Word⦄ (j : B → A) (i : ∀ x, T (j x)) (k : B → Fin 3),
      Fast u (fun x => w (j x)) → Fast u (fun x => t (j x) (i x)) → Small u k →
      Fast u (fun x => g (j x) (.inr (k x,.inl (.inl (i x))))))
    (wall : ∀ (s : Bool) ⦃B : Type⦄ ⦃u : B → Word⦄ (j : B → A) (i : ∀ x, P (j x)) (k : B → Fin 3),
      Fast u (fun x => w (j x)) → Fast u (fun x => p (j x) (i x)) → Small u k →
      Fast u (fun x => g (j x) (.inr (k x,if s then .inr (i x) else .inl (.inr (i x)))))) :
    Lookup w (fun x => corner (v x) (t x) (p x)) g := by
  intro B u j i hw hi
  apply bySum (f:=fun x => g (j x)) (i:=i) (c:=fun x => v (j x))
    (d:=fun x => high (t (j x)) (p (j x))) hi
  · intro C z r l h e
    exact orig (fun x => j (r x)) l (hw.via r h) e
  intro C z r l h e
  let a (x : C) := j (r x)
  let b (x : C) := (l x).1
  have d : Len z (fun x => (b x).val) := left e
  apply bySum (i:=fun x => (l x).2) (c:=fun x => sum (t (a x)) (p (a x))) (d:=fun x => p (a x))
    (f:=fun x y => g (a x) (.inr (b x,y))) (right e)
  · intro D o k m f s
    apply bySum (i:=m) (c:=fun x => t (a (k x))) (d:=fun x => p (a (k x)))
      (f:=fun x y => g (a (k x)) (.inr (b (k x),.inl y))) s
    · intro E y u n v t
      exact tile (fun x => a (k (u x))) n (fun x => b (k (u x)))
        (((hw.via r h).via k f).via u v) t (Small.fin ((d.via k f).via u v))
    · intro E y u n v t
      exact wall false (fun x => a (k (u x))) n (fun x => b (k (u x)))
        (((hw.via r h).via k f).via u v) t (Small.fin ((d.via k f).via u v))
  intro D o k m f s
  exact wall true (fun x => a (k x)) m (fun x => b (k x)) ((hw.via r h).via k f) s
    (Small.fin (d.via k f))

end
end VertexMachine.Paint
