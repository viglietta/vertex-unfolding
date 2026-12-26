import VertexMachine.BoardSquares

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

section
variable {X Y : Type} {c : X → Word} {d : Y → Word}

theorem pair_eq {x y x' y' : Word} : pairWords x y = pairWords x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg firstWord h,by simpa using congrArg secondWord h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem prod_inj (a : Function.Injective c) (b : Function.Injective d) :
    Function.Injective (prod c d) := fun _ _ h =>
  Prod.ext (a (pair_eq.mp h).1) (b (pair_eq.mp h).2)

theorem sum_inj (a : Function.Injective c) (b : Function.Injective d) :
    Function.Injective (sum c d) := by
  intro x y h
  cases x <;> cases y <;> simp [sum,a.eq_iff,b.eq_iff] at h ⊢ <;> exact h

theorem sigma_inj {Z : X → Type} {z : ∀ x, Z x → Word}
    (a : Function.Injective c) (b : ∀ x, Function.Injective (z x)) :
    Function.Injective (sigma c z) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  change pairWords (c x) (z x y) = pairWords (c u) (z u v) at h
  obtain rfl := a (pair_eq.mp h).1
  exact congrArg (Sigma.mk x) (b x (pair_eq.mp h).2)

theorem subtype_inj {P : X → Prop} (a : Function.Injective c) :
    Function.Injective (fun x : {x // P x} => c x.val) :=
  fun _ _ h => Subtype.ext (a h)

theorem key_inj {k : ℕ} : Function.Injective (@key k) := by
  intro x y h
  exact Fin.ext (by simpa [key,rep,List.replicate_inj] using h)

theorem bool_inj : Function.Injective (fun b : Bool => [b]) :=
  fun _ _ e => (List.cons.inj e).1

end

def gridCode {L : ℕ} : GridPieces L → Word := sigma branches (fun _ => padCode)

def latticeCode {L : ℕ} : LatticeEdges L → Word := sigma branches (fun _ p => padCode p.val)

section
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {L : ℕ}

def mainCode : Main Q → Word := sum gridCode twigCode
def edgeCode : Edges Q → Word := sum latticeCode (sum twigCode pivots)

theorem branches_inj : Function.Injective (@branches L) :=
  sum_inj (prod_inj key_inj key_inj) (prod_inj key_inj key_inj)

theorem pivots_inj : Function.Injective (@pivots L) :=
  sum_inj (sum_inj key_inj (prod_inj key_inj key_inj)) (prod_inj key_inj key_inj)

theorem address_inj : Function.Injective (@address L) :=
  prod_inj key_inj (prod_inj key_inj (prod_inj key_inj (prod_inj key_inj bool_inj)))

theorem tap_inj : Function.Injective (tapCode (Q:=Q)) :=
  fun _ _ h => Tap.addr_inj (address_inj (pair_eq.mp h).1)

theorem twig_inj : Function.Injective (twigCode (Q:=Q)) :=
  sigma_inj tap_inj (fun _ => sum_inj key_inj key_inj)

theorem grid_inj : Function.Injective (@gridCode L) :=
  sigma_inj branches_inj (fun _ => pad_inj)

theorem lattice_inj : Function.Injective (@latticeCode L) :=
  sigma_inj branches_inj (fun _ => subtype_inj pad_inj)

theorem main_inj : Function.Injective (mainCode (Q:=Q)) :=
  sum_inj grid_inj twig_inj

theorem edge_inj : Function.Injective (edgeCode (Q:=Q)) :=
  sum_inj lattice_inj (sum_inj twig_inj pivots_inj)

end

theorem givenFilter {X : A → Type} {l : ∀ x, Listing (X x)} {c : ∀ x, X x → Word}
    {P : ∀ x, X x → Prop} [∀ x, DecidablePred (P x)]
    (h : Given w l c)
    (p : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Bit v (fun x => decide (P (j x) (i x)))) :
    Given w (fun x => (l x).filter (P x)) (fun x i => c x i.val) := by
  apply givenFilterMap (f:=fun x a => if h : P x a then some (⟨a,h⟩ : Subtype (P x)) else none) h
  intro B u j i hw hi
  exact ((p j i hw hi).branch (hi.pair (Fast.const [])) (Fast.const [])).change fun x => by
    by_cases q : P (j x) (i x) <;> simp [q,emitIf]

open scoped Classical

theorem nonrootList {v : A → Node} (p : Len w n) (q : Fast w (fun x => nodeWord (v x))) :
    Given w (fun x => (squares (n x) (v x)).filter (· ≠ Trace.base _ _ _))
      (fun _ p => padCode p.val) := by
  apply givenFilter (squareList p q)
  intro B u r i _ hi
  have c : Fast u (fun x => padCode (Trace.base (n (r x)) designs (v (r x)))) := by
    refine (Fast.const (relativeCode (1,0))).change fun x => ?_
    change _ = relativeCode (delta _ (Trace.start _))
    simp [delta,Trace.start]
  exact ((hi.eq c).branch (Bit.const false) (Bit.const true)).change fun x => by
    simp [pad_inj.eq_iff]
    split <;> simp_all

theorem gridList (p : Len w n) :
    Given w (fun x => (Build.bodies (n x)).sigma fun i => squares (n x) (node i))
      (fun _ => gridCode) := by
  apply Given.sigmaRows (bodyList p)
  intro B v r i hw hi
  exact squareList (p.via r hw) (nodeRead hi)

theorem latticeList (p : Len w n) :
    Given w (fun x => (Build.bodies (n x)).sigma fun i => (squares (n x) (node i)).filter (· ≠ Trace.base _ _ _))
      (fun _ => latticeCode) := by
  apply Given.sigmaRows (bodyList p)
  intro B v r i hw hi
  exact nonrootList (p.via r hw) (nodeRead hi)

variable {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

theorem pieceList (h : EquationTime w Q) :
    Given w (fun x => pieces (Q x)) (fun _ => mainCode) :=
  Given.alt (gridList (dim h)) (twigList h)

theorem edgeList (h : EquationTime w Q) :
    Given w (fun x => edges (Q x)) (fun _ => edgeCode) :=
  Given.alt (latticeList (dim h)) (Given.alt (twigList h) (hingeList (dim h)))

end
end VertexMachine.Board
