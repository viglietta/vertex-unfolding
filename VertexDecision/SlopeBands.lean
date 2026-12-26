import VertexDecision.TreeSplit
import VertexDecision.Exits

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare
open scoped Classical

structure Band where
  mid : ℚ
  radius : ℚ
  pos : 0 < radius

namespace Band
variable (F : Band) {L : ℚ}

def one : Band := ⟨0,1,by norm_num⟩

def next (k : ℚ) (h : 0 < L) : Band :=
  ⟨F.mid+F.radius*k,F.radius/L,div_pos F.pos h⟩

def act (m : ℝ) := (F.mid:ℝ) + (F.radius:ℝ)*m
def slopes (L : ℚ) := F.act '' {m | |m| ≤ (L:ℝ)}
def carry (n : V2) : V2 := ((F.radius:ℝ)*n.1-(F.mid:ℝ)*n.2,n.2)

theorem positive : (0:ℝ) < F.radius := by exact_mod_cast F.pos

theorem member {k : ℚ} {h : 0 < L} {m : ℝ}
    (t : m ∈ (F.next k h).slopes L) :
    ∃ z : ℝ, |z-(k:ℝ)| ≤ 1 ∧ F.act z = m := by
  obtain ⟨a,ha,rfl⟩ := t
  have b : (0:ℝ) < L := by exact_mod_cast h
  refine ⟨k+a/(L:ℝ),?_,?_⟩
  · rw [add_sub_cancel_left,abs_div,abs_of_pos b,div_le_iff₀ b,one_mul]
    exact ha
  · simp [next,act]
    ring

theorem outward (n : V2) {k : ℚ} {h : 0 < L}
    (g : ∀ z : ℝ, |z-(k:ℝ)| ≤ 1 → 0 < n.1+n.2*z) :
    accepts (F.carry n) ((F.next k h).slopes L) := by
  intro m e
  obtain ⟨z,b,rfl⟩ := F.member e
  simp only [act,carry]
  linarith [mul_pos F.positive (g z b)]

theorem neg (n : V2) : F.carry (-n) = -(F.carry n) := by
  ext <;> simp [carry]
  ring

end Band

variable {U K R : Type} {A : Pins U K R}
namespace Ancestry
variable (P : A.Ancestry) (L : ℚ) (h : 0 < L) (k : R → ℚ)

def frame : U → Band
  | u => if _e : u = P.root then Band.one
    else (frame (P.prev u)).next (k (P.port u)) h
termination_by u => P.depth u
decreasing_by exact P.before u _e

theorem refine_frame {u v : U} (p : P.Child u v) :
    P.frame L h k v = (P.frame L h k u).next (k (P.port v)) h := by
  rw [frame,dite_eq_right p.1,p.2]

end Ancestry

variable {C N : R → V2} {B : ℚ} [Fintype R]

def taller (C : R → V2) (p : R) :=
  (Finset.univ.filter fun x => (C p).1 < (C x).1).card

theorem taller_lt {p q : R} (e : (C p).1 < (C q).1) :
    taller C q < taller C p := by
  apply Finset.card_lt_card
  constructor
  · intro x h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.trans (Finset.mem_filter.mp h).2⟩
  · intro h
    have t := h (show q ∈ Finset.univ.filter (fun x => (C p).1 < (C x).1) from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp t).2

def height (C : R → V2) (B : ℚ) (p : R) : ℚ := B+4+4*taller C p
def margin (R : Type) [Fintype R] (B : ℚ) := B+5+4*Fintype.card R
def guide (C N : R → V2) (B : ℚ) (p : R) :=
  if 0 < (N p).2 then height C B p else -height C B p

theorem height_gap {p q : R} (e : (C p).1 < (C q).1) :
    (height C B q:ℝ)+4 ≤ height C B p := by
  have a : (taller C q:ℝ)+1 ≤ taller C p := by exact_mod_cast taller_lt e
  simp only [height,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
  linarith

theorem margin_big : (B:ℝ) < margin R B := by
  simp only [margin,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
  linarith [(Nat.cast_nonneg (α := ℝ) (Fintype.card R))]

theorem height_big (p : R) : (B:ℝ)+4 ≤ height C B p := by
  simp only [height,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
  exact le_add_of_nonneg_right (by positivity)

theorem guide_bound (pos : 1 < B) (p : R) {z : ℝ} (a : |z-(guide C N B p:ℝ)| ≤ 1) :
    |z| ≤ (margin R B:ℝ) := by
  have b := height_big (C := C) (B := B) p
  have c : (1:ℝ) < B := by exact_mod_cast pos
  have d : (height C B p:ℝ)+1 ≤ margin R B := by
    have h : (taller C p:ℝ) ≤ Fintype.card R := by exact_mod_cast Finset.card_le_univ _
    simp only [height,margin,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
    linarith
  unfold guide at a
  split at a <;> simp only [Rat.cast_neg,abs_le] at a ⊢ <;> constructor <;> linarith

end VertexDecision.Cap.Pins
