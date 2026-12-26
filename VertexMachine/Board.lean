import VertexMachine.SourceInterface
import VertexDecision.GridListing

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.Trace VertexDecision.Trace.Build VertexDecision.Scan

namespace VertexMachine.Board
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {n m : A → ℕ} {u : B → Word}

abbrev Given (w : A → Word) {X : A → Type} (l : (x : A) → Listing (X x))
    (c : (x : A) → X x → Word) := Rows w (fun x => (l x).data) c

def prod {X Y : Type} (c : X → Word) (d : Y → Word) (a : X × Y) :=
  pairWords (c a.1) (d a.2)

def sum {X Y : Type} (c : X → Word) (d : Y → Word) : X ⊕ Y → Word
  | .inl x => false :: c x
  | .inr y => true :: d y

def sigma {X : Type} {Y : X → Type} (c : X → Word) (d : (x : X) → Y x → Word) (p : Σ x, Y x) :=
  pairWords (c p.1) (d p.1 p.2)

theorem concat (a b : List Word) :
    encodeList a ++ encodeList b = encodeList (a ++ b) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,encodeList,pairWords,List.append_assoc,ih,List.cons_append]

theorem block {X Y : Type} (l : List X) (f : X → List Y) (c : Y → Word) :
    (l.flatMap fun x => encodeList ((f x).map c)) = encodeList ((l.flatMap f).map c) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.flatMap_cons,List.map_append,ih,concat]

variable {X Y : A → Type} {l : (x : A) → Listing (X x)} {r : (x : A) → Listing (Y x)}
    {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}

theorem Given.pair (s : Given w l c) (t : Given w r d) :
    Given w (fun x => (l x).prod (r x)) (fun x => prod (c x) (d x)) := by
  let emit (x : A) (a : X x) :=
    encodeList (((r x).data.map (fun b => (a,b))).map (prod (c x) (d x)))
  have h : Rows w (fun x => (l x).data) emit := by
    apply Rows.transform s
    intro B v j i hw hc
    refine Fast.change (Rows.transform (Rows.via t j hw)
      (d:=fun x b => pairWords (c (j x) (i x)) (d (j x) b))
      (fun k _ hv hd => (hc.via k hv).pair hd)) ?_
    intro x
    simp only [emit,List.map_map,Function.comp_def,prod]
  exact (Rows.collect h).change fun _ => block _ _ _

theorem Given.alt (s : Given w l c) (t : Given w r d) :
    Given w (fun x => (l x).sum (r x)) (fun x => sum (c x) (d x)) := by
  have a := Rows.transform s (d:=fun x i => false::c x i) (fun _ _ _ h => (Fast.const [false]).cat h)
  have b := Rows.transform t (d:=fun x i => true::d x i) (fun _ _ _ h => (Fast.const [true]).cat h)
  apply Fast.change (a.cat b)
  intro x
  simp only [Listing.sum,List.map_append,List.map_map,Function.comp_def,sum,concat]

theorem Given.sigmaRows {Z : ∀ x, X x → Type} {ts : ∀ x i, Listing (Z x i)}
    {e : ∀ x i, Z x i → Word} (s : Given w l c)
    (p : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Given v (fun x => ts (j x) (i x)) (fun x => e (j x) (i x))) :
    Given w (fun x => (l x).sigma (ts x)) (fun x => sigma (c x) (e x)) := by
  let emit (x : A) (a : X x) :=
    encodeList (((ts x a).data.map (Sigma.mk a)).map (sigma (c x) (e x)))
  have h : Rows w (fun x => (l x).data) emit := by
    apply Rows.transform s
    intro B v j i hw hc
    refine Fast.change (Rows.transform (p j i hw hc)
      (d:=fun x b => pairWords (c (j x) (i x)) (e (j x) (i x) b))
      (fun k _ hv hd => (hc.via k hv).pair hd)) ?_
    intro x
    simp only [emit,List.map_map,Function.comp_def,sigma]
  exact (Rows.collect h).change fun _ => block _ _ _

theorem finite (p : Len w n) : Given w (fun x => Listing.fin (n x)) (fun _ => key) := enum p

def branches {L : ℕ} : Spine.Body L → Word :=
  sum (prod key key) (prod key key)
def pivots {L : ℕ} : Spine.Hinge L → Word :=
  sum (sum key (prod key key)) (prod key key)
def address {L : ℕ} : Tap.Address L → Word :=
  prod key (prod key (prod key (prod key (fun b => [b]))))

theorem bodyList (p : Len w n) : Given w (fun x => bodies (n x)) (fun _ => branches) := by
  have a := finite p
  have b := finite (p.add (Len.const 1))
  exact Given.alt (Given.pair b b) (Given.pair a a)

theorem hingeList (p : Len w n) : Given w (fun x => hinges (n x)) (fun _ => pivots) := by
  have a := finite p
  have b := finite (p.add (Len.const 1))
  exact Given.alt (Given.alt a (Given.pair a b)) (Given.pair a a)

theorem addressList (p : Len w n) : Given w (fun x => addresses (n x)) (fun _ => address) := by
  have a := finite (p.add (Len.const 1))
  exact Given.pair (finite (Len.const 6)) (Given.pair a (Given.pair a
    (Given.pair (finite (Len.const 8)) (l:=fun _ => Listing.fin 8)
      (r:=fun _ => Listing.bool) (d:=fun _ b => [b]) (Fast.const _))))

theorem dim {Q : ∀ x, Fin (m x) → Equation (Fin (n x))} (h : EquationTime w Q) :
    Len w (fun x => n x+3*m x) := h.columns.add (h.rows.times 3)

end
end VertexMachine.Board
