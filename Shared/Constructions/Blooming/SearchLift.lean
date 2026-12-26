import Blooming.SearchFrame

namespace Bloom.Search
open Spatial
variable {n : Nat}

def links (tr : Tree n) (s : Pose n) (i : Fin n) :=
  both (fun b => both (fun l => every (hingeBlock tr s i b l)))

noncomputable section

theorem turn_back (w : V) (t : ℝ) (x : V) : turn w t (turn w (-t) x) = x := by
  apply unique (cayley ..)
  have h := cayley w (-t) x
  unfold Equation at h ⊢
  rw [← neg_sub, h, neg_smul, neg_neg, add_comm]

theorem act_onto (D : Solid n) (σ : Fin n → Time) (j : Fin n) :
    Function.Surjective (D.action.act j (σ j)) := by
  intro x
  let a := D.hinge j
  refine ⟨a.origin + turn a.w (-(σ j).val) (x-a.origin),?_⟩
  change a.origin + turn a.w (σ j).val (_ - a.origin) = x
  rw [add_sub_cancel_left,turn_back,add_sub_cancel]

theorem onto (D : Solid n) (σ : Fin n → Time) (xs : List (Fin n)) :
    Function.Surjective (D.action.place σ xs) := by
  induction xs with
  | nil => exact fun y => ⟨y,rfl⟩
  | cons i xs ih => exact (act_onto D σ i).comp ih

variable {r : Packet n} {D : Solid n}
def Coherent (D : Solid n) (σ : Fin n → Time) (x : Face n → V) :=
  ∀ f, D.action.place σ (D.tree.path f) (x f) = x 0

theorem coherent_iff (D : Solid n) (σ : Fin n → Time) (x : Face n → V) :
    (∀ j, x (D.tree.parent j) = D.action.act j (σ j) (x j.succ)) ↔ Coherent D σ x := by
  constructor
  · intro h f
    apply D.tree.visit (P:=fun g => D.action.place σ (D.tree.path g) (x g) = x 0) _ _ f
    · rw [D.tree.root]; rfl
    intro i ih
    rw [D.tree.step,Action.append]
    rw [h] at ih
    exact ih
  · intro h i
    have a := h i.succ
    rw [D.tree.step,Action.append] at a
    exact (D.action.inject σ (D.tree.path (D.tree.parent i)) _ _).mp
      ((h (D.tree.parent i)).trans a.symm)

theorem lift_point (D : Solid n) (σ : Fin n → Time) (p : D.Point) :
    ∃ x : Face n → V, Coherent D σ x ∧ x p.face = p.p := by
  choose x hx using fun f => onto D σ (D.tree.path f) (D.motion.place σ p)
  have base := hx 0
  rw [D.tree.root] at base
  change x 0 = _ at base
  exact ⟨x,fun f => (hx f).trans base.symm,
    (D.action.inject σ (D.tree.path p.face) _ _).mp (hx p.face)⟩

theorem links_iff (rep : Represents r D) (v : Env n) (c : Calibrated r D v)
    (s : Pose n) (i : Fin n) (t : Time) (h : eval r.data v (clock n) = t.val) :
    Holds r.data v (links r.tree s i) ↔
      ∀ b l, Coherent D (schedule s i t b) (positions r.data v b l) := by
  simp only [links,both_iff,all_iff,hinge_eval rep v c s i t h,coherent_iff]

theorem position_root {s : Pose n} {i : Fin n} {t : Time} (x : Positions n)
    (coh : ∀ b l, Coherent D (schedule s i t b) (x b l))
    (l : Bool) (p : D.Point) (b : Bool) (a : x b l p.face = p.p) :
    x b l 0 = D.motion.place (schedule s i t b) p := by
  have h := coh b l p.face
  rw [a] at h
  exact h.symm

end
end Bloom.Search
