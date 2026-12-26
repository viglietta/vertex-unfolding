import VertexDecision.RimTour
import VertexDecision.RimNoncrossing

noncomputable section
namespace VertexDecision.Rim
open Flare Relation DiskSection.Seats
open scoped Classical

variable {X : Type} {R : X → X → Prop}

def avoid (R : X → X → Prop) (p q x y : X) :=
  R x y ∧ x ≠ p ∧ x ≠ q ∧ y ≠ p ∧ y ≠ q

def Bypass (R : X → X → Prop) (x y p q : X) := ReflTransGen (avoid R p q) x y

theorem Bypass.reverse (h : ∀ x y, R x y → R y x) {x y p q : X}
    (b : Bypass R x y p q) : Bypass R y x p q := by
  unfold Bypass at *
  induction b with
  | refl => exact .refl
  | tail _ e ih =>
    exact (ReflTransGen.single ⟨h _ _ e.1,e.2.2.2.1,e.2.2.2.2,e.2.1,e.2.2.1⟩).trans ih

namespace Tour
variable (t : Tour R)

theorem forward {p q : X} {a b : ℕ} (ab : a ≤ b) (last : b ≤ t.m)
    (safe : ∀ i, a ≤ i → i ≤ b → i ≠ t.rank p ∧ i ≠ t.rank q) :
    Bypass R (t.f a) (t.f b) p q := by
  induction b, ab using Nat.le_induction with
  | base => exact ReflTransGen.refl
  | succ b h ih =>
    have clear (i) (l : a ≤ i) (r : i ≤ b+1) : t.f i ≠ p ∧ t.f i ≠ q := by
      have e := t.at_rank (r.trans last)
      exact ⟨fun f => (safe i l r).1 (e.symm.trans (congrArg t.rank f)),
        fun f => (safe i l r).2 (e.symm.trans (congrArg t.rank f))⟩
    have now := clear b h (by omega)
    have next := clear (b+1) (by omega) le_rfl
    have old := ih (by omega) (fun i l r => safe i l (by omega))
    exact ReflTransGen.tail old ⟨t.path.step _ last,now.1,now.2,next⟩

theorem around {p q : X} {a b : ℕ} (a0 : a ≤ t.m) (b0 : b ≤ t.m)
    (pin : a < t.rank p ∧ t.rank p < b) (qin : a < t.rank q ∧ t.rank q < b) :
    Bypass R (t.f b) (t.f a) p q := by
  have left : Bypass R (t.f b) (t.f t.m) p q := t.forward b0 le_rfl (by intros; omega)
  have right : Bypass R (t.f 0) (t.f a) p q := t.forward (Nat.zero_le _) a0 (by intros; omega)
  have m := t.at_rank (i := t.m) le_rfl
  have z := t.at_rank (i := 0) (Nat.zero_le _)
  have bridge : avoid R p q (t.f t.m) (t.f 0) := by
    refine ⟨t.close,?_,?_,?_,?_⟩ <;> intro e <;> have h := congrArg t.rank e <;> omega
  exact ReflTransGen.trans (ReflTransGen.tail left bridge) right

theorem bypass {x y p q : X} (hx : ReflTransGen R (t.f 0) x)
    (hy : ReflTransGen R (t.f 0) y) (hp : ReflTransGen R (t.f 0) p)
    (hq : ReflTransGen R (t.f 0) q)
    (xp : x ≠ p) (xq : x ≠ q) (yp : y ≠ p) (yq : y ≠ q)
    (sep : ¬ interlace (t.rank x) (t.rank y) (t.rank p) (t.rank q)) :
    Bypass R x y p q := by
  obtain ⟨lx,ex⟩ := t.reaches hx
  obtain ⟨ly,ey⟩ := t.reaches hy
  have ep := (t.reaches hp).2
  have eq := (t.reaches hq).2
  have a : t.rank x ≠ t.rank p := fun h => xp (ex.symm.trans ((congrArg t.f h).trans ep))
  have b : t.rank x ≠ t.rank q := fun h => xq (ex.symm.trans ((congrArg t.f h).trans eq))
  have c : t.rank y ≠ t.rank p := fun h => yp (ey.symm.trans ((congrArg t.f h).trans ep))
  have d : t.rank y ≠ t.rank q := fun h => yq (ey.symm.trans ((congrArg t.f h).trans eq))
  unfold interlace at sep
  rw [← ex,← ey]
  rcases le_total (t.rank x) (t.rank y) with forward|reverse
  · by_cases mid : t.rank x < t.rank p ∧ t.rank p < t.rank y
    · exact (t.around lx ly mid (by omega : t.rank x < t.rank q ∧ t.rank q < t.rank y)).reverse
        t.regular.both
    exact t.forward forward ly (by intros; omega)
  · by_cases mid : t.rank y < t.rank p ∧ t.rank p < t.rank x
    · exact t.around ly lx mid (by omega)
    exact (t.forward (p := p) (q := q) reverse lx (by intros; omega)).reverse t.regular.both

end Tour

variable {V F : Type}

def NoncrossingAt (uses : F → V → Prop) (adj : V → V → Prop) (x : V) (contact : F → F → Prop) :=
  ∀ f g p q, contact f g → contact p q → f ≠ p → f ≠ q → g ≠ p → g ≠ q →
    Bypass (linkEdges uses adj x) (.inl f) (.inl g) (.inl p) (.inl q)

end VertexDecision.Rim
