import VertexMachine.PaintPatch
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


structure GridT (w : A → Word) {I J : A → Type} (e : ∀ x, I x → Word)
    (f : ∀ x, J x → Word) {N : A → ℕ}
    (G : ∀ x, GridSweep.Data (I x) (J x) (N x)) : Prop where
  count : Len w N
  base : ∀ ⦃B : Type⦄ ⦃u : B → Word⦄ (j : B → A) (i : ∀ x, I (j x)),
    Fast u (fun x => w (j x)) → Fast u (fun x => e (j x) (i x)) →
    TriT u (fun x => (G (j x)).base (i x))
  top : ∀ ⦃B : Type⦄ ⦃u : B → Word⦄ (j : B → A) (i : ∀ x, I (j x)) (k : ∀ x, Fin (N (j x))),
    Fast u (fun x => w (j x)) → Fast u (fun x => e (j x) (i x)) → Ix u k →
    QXYZ u (fun x => (G (j x)).top (i x) (k x))
  panel : ∀ ⦃B : Type⦄ ⦃u : B → Word⦄ (j : B → A) (i : ∀ x, J (j x)),
    Fast u (fun x => w (j x)) → Fast u (fun x => f (j x) (i x)) →
    TriT u (fun x => (G (j x)).panel (i x))

theorem GridT.via (h : GridT w e f G) (j : B → A) (s : Fast u (fun x => w (j x))) :
    GridT u (fun x => e (j x)) (fun x => f (j x)) (fun x => G (j x)) :=
  ⟨h.count.via j s,fun ⦃_ _⦄ r i v => h.base (j ∘ r) i (s.via r v),
    fun ⦃_ _⦄ r i k v => h.top (j ∘ r) i k (s.via r v),
    fun ⦃_ _⦄ r i v => h.panel (j ∘ r) i (s.via r v)⟩

theorem tableT [∀ x, DecidableEq (I x)] (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h)
    (r : Len w n) (l : Lookup w e (fun x i => [o x i]))
    (d : Lookup w f (fun x j => tri (v x) (t x) (p x) (fixed x j))) (sz : Len w N) :
    GridT w e f (fun x => (h x).table (q x) (n x) (o x) (fixed x) (N x)) := by
  refine ⟨sz,?_,?_,?_⟩
  · intro B u j i s y
    exact baseT (a.via j s) (b.via j s) (r.via j s) (l.via j s) y
  · intro B u j i k s y z
    exact apexT (patchT (a.via j s) (b.via j s) (r.via j s) (l.via j s) y
      (sz.via j s) z)
  · intro B u j i s y
    exact triangleT (a.via j s) (b.via j s) (r.via j s) (d j i s y)

theorem sub3 (h : QXYZ w a) (l : QXYZ w b) : QXYZ w (fun x => a x - b x) :=
  ⟨subQ h.x l.x,subQ h.y l.y,subQ h.z l.z⟩

theorem testT (h : TriT w g) (p : QXYZ w a) :
    Bit w (fun x => (g x).test (a x)) := by
  have u := sub3 h.b h.a
  have v := sub3 h.c h.a
  have x := subQ (mulQ u.y v.z) (mulQ u.z v.y)
  have y := subQ (mulQ u.z v.x) (mulQ u.x v.z)
  have z := subQ (mulQ u.x v.y) (mulQ u.y v.x)
  have a := addQ (addQ (mulQ x p.x) (mulQ y p.y)) (mulQ z p.z)
  have b := addQ (addQ (mulQ x h.a.x) (mulQ y h.a.y)) (mulQ z h.a.z)
  apply (bneg ((subQ a b).eq (constant 0))).change
  intro j
  simp [GridSweep.Triangle.test,Print.ratInj.eq_iff]

theorem facetT (h : TriT w g) (p : QXYZ w a) (i : Fin 3) :
    TriT w (fun x => (g x).facet (a x) i) := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact ⟨h.c,p,h.a⟩
  · exact ⟨p,h.a,h.b⟩
  · exact ⟨h.b,h.c,p⟩

theorem scoreT (h : GridT w e f G) (l : Lookup w e (fun x i => key (tau x i)))
    (a : Fast w (fun x => e x (i x))) (b : Ix w k) :
    Lookup w (fun x => check (e x) (f x))
      (fun x j => [(G x).score (tau x) (i x) (k x) j]) := by
  have p := h.top id i k (Fast.self w) a b
  intro B u j v s z
  apply bySum (i:=v) (c:=fun x => prod key (e (j x))) (d:=fun x => f (j x))
    (f:=fun x c => [(G (j x)).score (tau (j x)) (i (j x)) (k (j x)) c]) z
  · intro C y r d o t
    have w0 := s.via r o
    have q := h.base (j ∘ r) (fun x => (d x).2) w0 (right t)
    have u0 := h.top (j ∘ r) (fun x => (d x).2) (fun x => tau (j (r x)) (d x).2)
      w0 (right t) (l (j ∘ r) (fun x => (d x).2) w0 (right t))
    have idx : Small y (fun x => (d x).1) := Small.fin (left t)
    exact idx (fun a x => [(((G (j (r x))).base (d x).2).facet
      ((G (j (r x))).top (d x).2 (tau (j (r x)) (d x).2)) a).test
        ((G (j (r x))).top (i (j (r x))) (k (j (r x))))])
      (fun m => testT (facetT q u0 m) (p.via (j ∘ r) w0))
  · intro C y r d o t
    exact testT (h.panel (j ∘ r) d (s.via r o) t) (p.via (j ∘ r) (s.via r o))

end
end VertexMachine.Paint
