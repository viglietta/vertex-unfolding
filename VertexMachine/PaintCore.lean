import VertexMachine.PaintSweep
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
variable {a b y : A → Space} {s : A → Bool} {z : A → ℚ}
  {g d0 : A → GridSweep.Triangle} {pa : A → PatchUnit} {o : ∀ x, I x → Bool}
  {i : ∀ x, I x} {N : A → ℕ} {k : ∀ x, Fin (N x)}
variable {G : ∀ x, GridSweep.Data (I x) (J x) (N x)} {tau : ∀ x, I x → Fin (N x)}
  {lines : ∀ x, List (GridSweep.Check (I x) (J x))} {steps : ∀ x, List (I x)}
  {fixed : ∀ x, J x → Cap.Triangle (V x) (T x) (P x)}

variable {D : A → Type} {bd : ∀ x, D x → Word} {base : ∀ x, D x → Space}

theorem byCode {g : ∀ x, X x ⊕ Y x → Word}
    (a : Lookup w c (fun x i => g x (.inl i))) (b : Lookup w d (fun x i => g x (.inr i))) :
    Lookup w (fun x => sum (c x) (d x)) g := by
  intro B u j i s z
  apply bySum (i:=i) (c:=fun x => c (j x)) (d:=fun x => d (j x)) (f:=fun x => g (j x)) z
  · intro C y r k h t
    exact a (j ∘ r) k (s.via r h) t
  · intro C y r k h t
    exact b (j ∘ r) k (s.via r h) t

theorem diskCode {g : ∀ x, Disk (T x) (P x) (I x) → Word}
    (a : Lookup w (fun x => sum (sum (t x) (p x)) (p x)) (fun x i => g x (.inl (.inl i))))
    (b : ∀ j : Row, Lookup w e (fun x i => g x (tag j i))) :
    Lookup w (fun x => Print.disk (t x) (p x) (e x)) g := by
  apply byCode
  · apply byCode a
    apply byCode (b 0)
    exact byCode (b 1) (b 2)
  · exact byCode (b 3) (b 4)

theorem upperT [∀ x, DecidableEq (I x)] (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h)
    (r : Len w n) (l : Lookup w e (fun x i => [o x i])) (sz : Len w N)
    (depth : Qval w z) (sweep : Lookup w e (fun x i => key (tau x i))) :
    Lookup w (fun x => sum (v x) (prod key (Print.disk (t x) (p x) (e x))))
      (fun x i => Print.xyz ((h x).upper (q x) (n x) (o x) (z x) (tau x) i)) := by
  apply byCode
  · intro B u j i s y
    exact locationT a b r j (fun x => .inl (i x)) s ((Fast.const [false]).cat y)
  intro B u j i s y
  have idx : Small u (fun x => (i x).1) := Small.fin (left y)
  apply idx (fun k x => Print.xyz ((h (j x)).upper (q (j x)) (n (j x)) (o (j x))
      (z (j x)) (tau (j x)) (.inr (k,(i x).2))))
  intro k
  have d : Lookup u (fun x => Print.disk (t (j x)) (p (j x)) (e (j x)))
      (fun x m => Print.xyz ((h (j x)).upper (q (j x)) (n (j x)) (o (j x))
        (z (j x)) (tau (j x)) (.inr (k,m)))) := by
    apply diskCode
    · intro C z0 d i h0 hi
      exact locationT a b r (j ∘ d) (fun x => .inr (k,i x)) (s.via d h0)
        ((Fast.const [true]).cat ((Fast.const (key k)).pair hi))
    · intro m C z0 d i h0 hi
      have w0 := s.via d h0
      have pa := patchT (a.via (j ∘ d) w0) (b.via (j ∘ d) w0) (r.via (j ∘ d) w0)
        (l.via (j ∘ d) w0) hi (sz.via (j ∘ d) w0)
        (k:=fun x => tau (j (d x)) (i x)) (sweep (j ∘ d) i w0 hi)
      apply (Print.toCode (clipT pa (depth.via (j ∘ d) w0) m k)).change
      intro x
      simp only [Header.upper,read_tag,Function.comp_apply]
  exact d.get (i:=fun x => (i x).2) (right y)

theorem coreT [∀ x, DecidableEq (I x)] (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h)
    (r : Len w n) (l : Lookup w e (fun x i => [o x i])) (sz : Len w N)
    (depth : Qval w z) (sweep : Lookup w e (fun x i => key (tau x i)))
    (bot : Lookup w bd (fun x i => Print.xyz (base x i))) :
    Lookup w (fun x => core (v x) (t x) (p x) (e x) (bd x))
      (fun x i => Print.xyz ((h x).core (q x) (n x) (o x) (z x) (tau x) (base x) i)) := by
  apply byCode
  · exact upperT a b r l sz depth sweep
  · exact bot


end
end VertexMachine.Paint
