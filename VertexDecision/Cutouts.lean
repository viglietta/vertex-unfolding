import VertexDecision.Descriptor
import VertexDecision.KitSpace
import VertexDecision.Profiles

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate
open scoped Classical

instance poleFinite : Fintype Pole :=
  Fintype.ofList [.top,.bottom,.left,.right] (by intro p; cases p <;> simp)

def quarter : Pole → V2 → V2
  | .bottom => id
  | .right => turn
  | .top => turn ∘ turn
  | .left => turn ∘ turn ∘ turn

namespace Descriptor

def outlineAt (s : ℝ) : Descriptor → List V2
  | .tile a b c d => ordinary s a b c d
  | .station o g => Lock.Plate.station s o g
  | .link => 0 :: Lock.Plate.link ((delta s)^2)
  | .plank _ => 0 :: bar ((delta s)^2)
  | .pendant => 0 :: Lock.Plate.pendant (delta s)

def factor (s : ℝ) : Descriptor → ℝ
  | .tile .. | .station .. => (2/5)^2
  | .link => 2*s^4
  | .plank l => 10000+(if l then s^4 else 0)^2
  | .pendant => 1/25

def apex (s : ℝ) : Descriptor → V2
  | .station _ .tether => (0,5/2*(3-s^2))
  | .station _ (.jaw ..) => (0,15/2)
  | _ => 0

def atFlag (d : Descriptor) (s : ℝ) : Flag → V2
  | .face w => quarter w 0
  | .short w => quarter w (short s)
  | .long w => quarter w (long s)
  | .tip => d.apex s
  | .tail => E

def cornerSet (d : Descriptor) (s : ℝ) := Lock.Plate.corners (d.outlineAt s)

end Descriptor

abbrev Tags {U : Type} (D : U → Descriptor) :=
  {z : U × Pole × Bool // if z.2.2 then (D z.1).owns z.2.1 = true else (D z.1).bonded z.2.1 = true}

def markAt {U : Type} {D : U → Descriptor} (t : Tags D) :=
  if t.val.2.2 then Flag.long t.val.2.1 else Flag.short t.val.2.1

theorem marking {U : Type} {D : U → Descriptor} (t : Tags D) :
    (D t.val.1).required (markAt t) = true := by
  obtain ⟨⟨u,w,c⟩,v⟩ := t
  cases c <;> exact v

def tagList (s : ℝ) := 0 :: rim (2*s) ((delta s)^2)
def tagFactor (s : ℝ) : ℝ := (2/5)^2/(1+s^2)

theorem tag_set (s : ℝ) : Lock.Plate.corners (tagList s) = tagShape s := rim_set _ _

variable {U K : Type} (D : U → Descriptor) (s : ℝ)

def sheet : U ⊕ Tags D → List V2 := Sum.elim (fun u => (D u).outlineAt s) (fun _ => tagList s)
def factor : U ⊕ Tags D → ℝ := Sum.elim (fun u => (D u).factor s) (fun _ => tagFactor s)

def Installed (G : Cap.Links U K) (socket : K ⊕ K → Socket)
    (f : U ⊕ Tags D → V2 → V2) :=
  (∀ u, ∀ x ∈ Lock.Plate.corners (sheet D s u), ∀ y ∈ Lock.Plate.corners (sheet D s u),
    sq2 (f u x - f u y) = factor D s u * sq2 (x-y)) ∧
  (∀ u v, u ≠ v → Apart (f u '' Lock.Plate.corners (sheet D s u))
    (f v '' Lock.Plate.corners (sheet D s v))) ∧
  (∀ i, f (.inl (G.left i)) ((D (G.left i)).atFlag s (socket (.inl i)).flag) =
    f (.inl (G.right i)) ((D (G.right i)).atFlag s (socket (.inr i)).flag)) ∧
  (∀ t : Tags D, f (.inl t.val.1) ((D t.val.1).atFlag s (markAt t)) = f (.inr t) 0)

end VertexDecision.Trace.Build
