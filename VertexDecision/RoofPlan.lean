import VertexDecision.Slotted
import VertexDecision.Patch

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Flare.Plane
open scoped Classical

variable {V T P : Type} (L : Outline V T P) (special : P) (low : V → V2)
variable (h : Side T → V2) (mouth : Bool → P → Bool → V2) (z : Bool × P → V2)

def slotPlan (b : Bool) (p : P) : Fin 3 → V2
  | 0 => mouth b p false
  | 1 => z (b,p)
  | 2 => mouth b p true

def highAt : High T P → V2
  | (i,.inl (.inl t)) => h (i,t)
  | (i,.inl (.inr p)) => slotPlan mouth z false p i
  | (i,.inr p) => slotPlan mouth z true p i

def placeAt := Sum.elim low (highAt h mouth z)

def signed (v : Corner V T P → V2) (t : Triangle V T P) :=
  Cell.turn (v (.inr t.a)) (v (.inr t.b)) (v t.c)

theorem highAt_slot (b : Bool) (p : P) (i : Fin 3) :
    highAt h mouth z (slot b p i) = slotPlan mouth z b p i := by cases b <;> rfl

theorem highAt_hub (s : Side T) : highAt h mouth z (hub s) = h s := rfl

variable {L special low h mouth z}

theorem Slotted.high (a : L.Slotted special low h mouth z) (k : Old T P) :
    Cell.turn (highAt h mouth z (0,k)) (highAt h mouth z (1,k))
      (highAt h mouth z (2,k)) ≠ 0 := by
  have each (b : Bool) (p : P) :
      Cell.turn (mouth b p false) (z (b,p)) (mouth b p true) ≠ 0 := by
    have ok := (a.fan b p).1
    have neg : Cell.turn (mouth b p false) (z (b,p)) (mouth b p true) =
        -Cell.turn (z (b,p)) (mouth b p false) (mouth b p true) := by
      simp [Cell.turn,det]; ring
    rw [neg]
    exact neg_ne_zero.mpr ok.ne'
  rcases k with (t|p)|p
  · exact (a.hubs.inside (0,t)).ne'
  · exact each false p
  · exact each true p

private theorem swap_turn {a b c : V2} (p : 0 < Cell.turn a b c) :
    Cell.turn a c b ≠ 0 := by
  have e : Cell.turn a c b = -Cell.turn a b c := by simp [Cell.turn,det]; ring
  rw [e]
  exact neg_ne_zero.mpr p.ne'

theorem Slotted.end_triangle (a : L.Slotted special low h mouth z) (w : Option P) :
    signed (placeAt low h mouth z) (L.exitFan special w) ≠ 0 := by
  have e := a.finish (last special w).1 (last special w).2
  unfold wallHub at e
  rw [host_last] at e
  simp only [signed,exitFan,placeAt,Sum.elim_inl,Sum.elim_inr,highAt_slot,highAt_hub]
  rw [Cell.rotate]
  exact e.ne'

theorem Slotted.entry_triangle (a : L.Slotted special low h mouth z) (b : Bool) (p : P) :
    signed (placeAt low h mouth z) (L.entryFan special b p) ≠ 0 := by
  unfold entryFan
  dsimp only
  split
  · next g =>
    rcases g with ⟨rfl,ne⟩
    exact (a.gap p ne).ne'
  · simp only [signed,placeAt,Sum.elim_inl,Sum.elim_inr,highAt_slot,highAt_hub]
    rw [Cell.rotate,Cell.rotate]
    exact swap_turn (a.start b p)

theorem Slotted.nondegenerate (a : L.Slotted special low h mouth z) (i : Raw T P) :
    signed (placeAt low h mouth z) (L.roof special i) ≠ 0 := by
  rcases i with s|s|⟨i,b,p⟩
  · unfold signed
    rw [Cell.rotate,Cell.rotate]
    exact swap_turn (a.hubs.sector s)
  · by_cases same : L.mate s = s
    · obtain ⟨w,rfl⟩ := (L.fixed _).mp same
      rw [L.roof_wall]
      exact a.end_triangle w
    · rw [L.roof_flip special same]
      unfold signed
      rw [Cell.rotate,Cell.rotate]
      exact swap_turn (a.hubs.flip same)
  · rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
    · exact a.entry_triangle b p
    · simp only [roof,notch,signed,placeAt,Sum.elim_inr,highAt_slot,highAt_hub]
      rw [Cell.rotate]
      exact (a.fan b p).2.2.ne'
    · simp only [roof,notch,signed,placeAt,Sum.elim_inr,highAt_slot,highAt_hub]
      exact (a.fan b p).2.1.ne'

theorem Slotted.order (a : L.Slotted special low h mouth z) (i : Raw T P) (b : Bool) :
    signed (placeAt low h mouth z) ((L.roof special i).order b) ≠ 0 := by
  have ok := a.nondegenerate i
  cases b
  · exact ok
  · let f := placeAt low h mouth z
    have e (t : Triangle V T P) : signed f (t.order true) = -signed f t := by
      simp [signed,Triangle.order,Cell.turn,det]; ring
    rw [e]
    exact neg_ne_zero.mpr ok

end VertexDecision.Cap.Outline
