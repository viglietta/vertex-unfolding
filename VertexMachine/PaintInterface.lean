import VertexMachine.Names
import VertexMachine.PrintChoice
import VertexMachine.PrintCodes
import VertexMachine.Bound
import VertexDecision.RoofDriver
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


def high {T P : Type} (t : T → Word) (p : P → Word) : High T P → Word :=
  prod key (sum (sum t p) p)
def corner {V T P : Type} (v : V → Word) (t : T → Word) (p : P → Word) : Corner V T P → Word :=
  sum v (high t p)
def tri {V T P : Type} (v : V → Word) (t : T → Word) (p : P → Word) (a : Cap.Triangle V T P) :=
  pairWords (high t p a.a) (pairWords (high t p a.b) (corner v t p a.c))
def check {I J : Type} (e : I → Word) (f : J → Word) : GridSweep.Check I J → Word :=
  sum (prod key e) f
def core {V T P I B : Type} (v : V → Word) (t : T → Word) (p : P → Word)
    (e : I → Word) (b : B → Word) : (V ⊕ Fin 3 × Disk T P I) ⊕ B → Word :=
  sum (sum v (prod key (Print.disk t p e))) b

def xy (p : Select.Point) := pairWords (ratWord p.1) (ratWord p.2)
def wall (a : Select.Wall) :=
  pairWords (xy a.a) (pairWords (xy a.span) (pairWords (xy a.speed) (ratWord a.rate)))

def Lookup (w : A → Word) {X : A → Type} (c g : ∀ x, X x → Word) :=
  ∀ ⦃B : Type⦄ ⦃u : B → Word⦄ (j : B → A) (i : ∀ x, X (j x)),
    Fast u (fun x => w (j x)) → Fast u (fun x => c (j x) (i x)) →
    Fast u (fun x => g (j x) (i x))

structure RecipeTime (w : A → Word) {V T P I : A → Type} (v : ∀ x, V x → Word)
    (t : ∀ x, T x → Word) (p : ∀ x, P x → Word) (e : ∀ x, I x → Word)
    {m : A → ℕ} (q : ∀ x, Recipe (V x) (T x) (P x) (I x) (m x)) : Prop where
  count : Len w m
  low : Lookup w v (fun x i => xy ((q x).low i))
  rank : Lookup w t (fun x i => key ((q x).rank i))
  base : ∀ k, Lookup w t (fun x i => v x ((q x).base (k,i)))
  shaft : ∀ b, Lookup w p (fun x i => v x ((q x).shaft b i))
  triangle : Lookup w e (fun x i => tri (v x) (t x) (p x) ((q x).tri i))
  tiles : Rows w (fun x => (q x).tiles) t
  corners : Rows w (fun x => (q x).corners) v
  steps : Rows w (fun x => (q x).steps) e
  inj : ∀ x, Function.Injective (e x)

structure HeaderTime (w : A → Word) {V T P : A → Type} (v : ∀ x, V x → Word)
    (t : ∀ x, T x → Word) (p : ∀ x, P x → Word)
    (h : ∀ x, Header (V x) (T x) (P x)) : Prop where
  origin : Lookup w v (fun x i => xy ((h x).origin i))
  walls : ∀ b, Lookup w p (fun x i => wall ((h x).wall b i))
  keys : ∀ b, Lookup w p (fun x i => prod key (t x) ((h x).key b i))
  height : Qval w (fun x => (h x).H)
  step : Qval w (fun x => (h x).h)
  nu : Qval w (fun x => (h x).ν)
  delta : Qval w (fun x => (h x).δ)
  rate : Qval w (fun x => (h x).r)

theorem Lookup.via {g : ∀ x, X x → Word} (a : Lookup w c g) (j : B → A)
    (s : Fast u (fun x => w (j x))) :
    Lookup u (fun x => c (j x)) (fun x => g (j x)) :=
  fun ⦃_ _⦄ k i z b => a (fun x => j (k x)) i (s.via k z) b

theorem Lookup.get {g : ∀ x, X x → Word} (a : Lookup w c g) {i : ∀ x, X x}
    (p : Fast w (fun x => c x (i x))) : Fast w (fun x => g x (i x)) := a id i (Fast.self w) p

theorem RecipeTime.via (a : RecipeTime w v t p e q) (j : B → A)
    (s : Fast u (fun x => w (j x))) :
    RecipeTime u (fun x => v (j x)) (fun x => t (j x)) (fun x => p (j x)) (fun x => e (j x))
      (fun x => q (j x)) :=
  ⟨a.count.via j s,Lookup.via a.low j s,Lookup.via a.rank j s,
   fun k => Lookup.via (a.base k) j s,fun b => Lookup.via (a.shaft b) j s,
   Lookup.via a.triangle j s,Rows.via a.tiles j s,Rows.via a.corners j s,
   Rows.via a.steps j s,fun x => a.inj (j x)⟩

theorem HeaderTime.via (a : HeaderTime w v t p h) (j : B → A)
    (s : Fast u (fun x => w (j x))) :
    HeaderTime u (fun x => v (j x)) (fun x => t (j x)) (fun x => p (j x)) (fun x => h (j x)) :=
  ⟨Lookup.via a.origin j s,fun b => Lookup.via (a.walls b) j s,fun b => Lookup.via (a.keys b) j s,
   a.height.via j s,a.step.via j s,a.nu.via j s,a.delta.via j s,a.rate.via j s⟩

end
end VertexMachine.Paint
