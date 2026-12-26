import VertexDecision.DiskShortRoofFloor
import VertexDecision.FrameRecoverOrder
import VertexDecision.OrientedMatch

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}


variable {d : Fin 3}

def clockwise (D : Direction (has d) (edge d)) (i : Index) :=
  D.forward (cap i) tip (band (next i))

theorem across_tip (D : Direction (has d) (edge d)) (i : Index) :
    clockwise D (next i) ↔ clockwise D i := by
  have a : band (next (next i)) ≠ band (next i) :=
    fun e => next_ne _ (Option.some.inj (Sum.inr.inj e))
  have p : cap (next i) ≠ cap i := fun e => next_ne i (Prod.mk.inj e).2
  have k := D.through (f:=cap (next i)) a (.inl (.peak _)) (.inl (.peak _)) rfl (.inr rfl) (.inl rfl)
  have q := D.opposite p (.inl (.peak (next i))) rfl (.inl rfl) rfl (.inr rfl)
  exact k.trans ((not_congr q).trans not_not)

theorem around_tip (D : Direction (has d) (edge d)) (i : Index) :
    clockwise D i ↔ clockwise D 0 := by
  generalize he : i.val = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases e : i = 0
    · rw [e]
    have dec := (by decide : ∀ i : Index, i ≠ 0 → (before i).val < i.val) i e
    have k := across_tip D (before i)
    rw [next_before] at k
    exact k.trans (ih _ (dec.trans_eq he) _ rfl)

theorem at_side (D : Direction (has d) (edge d)) (i : Index) :
    D.forward (side i) (band i) (band (next i)) ↔ clockwise D i := by
  have h := D.reverse (f:=cap i) (.inl (.peak (next i))) rfl (.inr rfl)
  have a : tip ≠ band i := by simp [tip,band]
  have k := D.through (f:=cap i) a (.inr (.peak (next i))) (.inr (.ledge i)) (.inr rfl) rfl (.inl rfl)
  have q := D.reverse (f:=cap i) (.inr (.ledge i)) (.inr rfl) (.inl rfl)
  have p := D.opposite (f:=cap i) (g:=side i) (by simp [cap,side]) (.inl (.ledge i))
    (.inl rfl) (.inr rfl) (.inl rfl) (.inr rfl)
  unfold clockwise
  rw [h,k,q,p,not_not,not_not]

def reflected (D : Direction (has d) (edge d)) : Bool := decide (¬ clockwise D 0)

theorem canonical (c : Profile) (D : Direction (has c.g) (edge c.g)) (f : ShortBand.Panel) :
    let (x,y,z) := triple c f
    edge c.g x y ∧ has c.g f x ∧ has c.g f y ∧ has c.g f z ∧ z ≠ x ∧ z ≠ y ∧
      (D.forward f x y ↔ reflected D = false) := by
  have criterion (i : Index) : clockwise D i ↔ reflected D = false := by
    rw [around_tip D i]
    simp [reflected]
  rcases f with ⟨_|_,i⟩
  · exact ⟨.inl (.ledge i),.inl rfl,.inr rfl,⟨rfl,.inl rfl⟩,show shoulder c i ≠ band i by simp [shoulder,base,band],
      show shoulder c i ≠ band (next i) by simp [shoulder,base,band],(at_side D i).trans (criterion i)⟩
  exact ⟨.inl (.peak _),rfl,.inr rfl,.inl rfl,show band i ≠ tip by simp [band,tip],
    fun e => next_ne i (Option.some.inj (Sum.inr.inj e.symm)),criterion i⟩

end VertexDecision.DiskSection.ShortBand.Profile.Roof
