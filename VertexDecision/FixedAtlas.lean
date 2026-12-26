import VertexDecision.TileCodes

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Cap Tilt Lock Lock.Plate VertexDecision.Array
open scoped Classical
set_option synthInstance.maxSize 16384

namespace Library
attribute [local instance] lab test rods

abbrev Model := Option Idx



def form : Model → List V2
  | none => tagList fixedS
  | some i => (kind (fixedS^4) i).outlineAt fixedS

def samples : Finset V2 :=
  Finset.univ.biUnion (fun i : Model => (form i).toFinset)

abbrev Token := ↥samples

def table (i : Model) (root : Bool) (a b : Token) : P2 :=
  let v := match i with
    | none => tagAxis fixedS
    | some e => facing (kind (fixedS^4) e) fixedS (if root then none else some a.val)
  Lens.applyTo v b.val

def nextPoint (xs : List V2) (x : V2) : V2 :=
  if h : Perimeter xs ∧ x ∈ Lock.Plate.corners xs then (h.1.around ⟨x,h.2⟩).val else x

def prevPoint (xs : List V2) (x : V2) : V2 :=
  if h : Perimeter xs ∧ x ∈ Lock.Plate.corners xs then (h.1.around.symm ⟨x,h.2⟩).val else x

def after (i : Model) (a b : Token) := decide (nextPoint (form i) a.val = b.val)
def before (i : Model) (a b : Token) := decide (prevPoint (form i) a.val = b.val)

end Library

attribute [local instance] Library.lab Library.test Library.rods

variable {m n : ℕ} (Q : Fin m → Equation (Fin n))

def model : (boards Q).Panels → Library.Model
  | .inl y => some (coded Q y)
  | .inr _ => none

theorem model_ok (u : (boards Q).Panels) :
    Library.form (model Q u) = (printKit Q).list u := by
  cases u with
  | inl y => rw [model,Library.form,coded_ok]; rfl
  | inr t => rfl

def token (x : (printKit Q).Flag) : Library.Token :=
  ⟨x.2.val,Finset.mem_biUnion.mpr ⟨model Q x.1,Finset.mem_univ _,by
    rw [model_ok,List.mem_toFinset]; exact x.2.property⟩⟩

theorem lookup (root : (boards Q).Panels)
    (entry : (boards Q).Panels → (printKit Q).Flag) (x : (printKit Q).Flag) :
    Library.table (model Q x.1) (decide (x.1 = root)) (token Q (entry x.1)) (token Q x) =
    (boards Q).punched fixed_tiny root entry x := by
  rcases x with ⟨y|t,z⟩
  · simp only [model,Library.table,coded_ok,decide_eq_true_eq]
    by_cases e : Sum.inl y = root <;>
      simp only [e,ite_true,ite_false,Skeleton.punched,Kit.place,Skeleton.tiltAt,token] <;> rfl
  · rfl

end VertexDecision.Trace.Build
