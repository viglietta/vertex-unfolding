import VertexDecision.UniversalBoughStem
import VertexDecision.UniversalRegularPair

noncomputable section
namespace VertexDecision.Universal.Bough
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Site)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v w : Distance.Block Q} {e : Rail u h Q} {p q : Pt}

open Regular (other edge cell paired)
open Wire (Sheet route)

def Needs (e : Rail u h Q) (t : Distance.Block Q × Bool) :=
  Block.cell t.1 = Regular.socket e t.2 ∧ Mark t.1

theorem unique {a b : Distance.Block Q × Bool} (x : Needs e a) (y : Needs e b) : a = b := by
  obtain ⟨v,f⟩ := a
  obtain ⟨w,g⟩ := b
  obtain ⟨p,i⟩ := x
  obtain ⟨q,j⟩ := y
  have k : f = g := by
    cases f <;> cases g
    · rfl
    · exact (isolated (e:=e) p q i j).elim
    · exact (isolated (e:=e) q p j i).elim
    rfl
  subst g
  exact Prod.ext (Block.injective (p.trans q.symm)) rfl

def set (e : Rail u h Q) (b : Bool) :=
  if k : ∃ t, Needs e t then (orient k.choose_spec.1).choose else b

theorem chosen {f : Bool} (a : Block.cell v = Regular.socket e f) (s : Mark v) (b : Bool) :
    Accept v e f (set e b) := by
  have t : Needs e (v,f) := ⟨a,s⟩
  have k : ∃ z, Needs e z := ⟨_,t⟩
  rw [set,dite_eq_left k]
  have z : ∀ t, (c : Needs e t) → t = (v,f) →
      Accept v e f (orient c.1).choose := by
    rintro _ c rfl
    exact (orient c.1).choose_spec
  exact z _ k.choose_spec (unique k.choose_spec t)

theorem free (l : Lattice.LeadsOf u h Q) (b : Bool) :
    set (.inr (.inr l) : Rail u h Q) b = b := by
  rw [set,dite_eq_right]
  rintro ⟨⟨v,f⟩,a,d⟩
  cases f
  · obtain rfl := Block.injective (show Block.cell v = Block.cell (.inr (Wire.mouth l) : Distance.Block Q) from a)
    exact end_thin l d
  rcases v with g|t
  · exact Outlet.off_grid (.inr l : Outlet.Joint u h Q) g a.symm
  exact Outlet.no_end t l a

def sense (preset : Sheet u h Q → Bool) (i : Sheet u h Q) :=
  match i with
  | .inl (.inl (.inr k)) => set (.inl k : Rail u h Q) (preset i)
  | .inl (.inr (.inl (s,false))) => set (.inr (.inl s) : Rail u h Q) (preset i)
  | _ => preset i

theorem sense_edge (preset : Sheet u h Q → Bool) (e : Rail u h Q) :
    sense preset (edge e) = set e (preset (edge e)) := by
  rcases e with k|s|l
  · rfl
  · rfl
  exact (free l _).symm

theorem sense_tail (preset : Sheet u h Q → Bool) (l : Lattice.LeadsOf u h Q) :
    sense preset (.inl (Wire.tail l)) = preset (.inl (Wire.tail l)) := rfl

theorem sense_device (preset : Sheet u h Q → Bool) (i : Lattice.Parts Q) :
    sense preset (.inr i) = preset (.inr i) := rfl

def Compatible (a : Sheet u h Q → Bool) :=
  ∀ (v : Distance.Block Q) (e : Rail u h Q) (f : Bool), Mark v →
    Block.cell v = Regular.socket e f → Accept v e f (a (edge e))

theorem compatible (preset : Sheet u h Q → Bool) : Compatible (sense preset) := by
  intro v e f t a
  rw [sense_edge]
  exact chosen a t _

theorem unchanged (preset : Sheet u h Q → Bool) (e : Rail u h Q)
    (a : ∀ v f, Block.cell (Q:=Q) v = Regular.socket e f → ¬ Mark v) :
    sense preset (edge e) = preset (edge e) := by
  rw [sense_edge,set,dite_eq_right]
  rintro ⟨⟨v,f⟩,x,y⟩
  exact a v f x y

theorem assignment (preset : Sheet u h Q → Bool) :
    ∃ a : Sheet u h Q → Bool, Compatible a ∧
      (∀ l, a (.inl (Wire.tail l)) = preset (.inl (Wire.tail l))) ∧
      (∀ i, a (.inr i) = preset (.inr i)) :=
  ⟨sense preset,compatible preset,sense_tail preset,sense_device preset⟩

end VertexDecision.Universal.Bough

