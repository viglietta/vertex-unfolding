import VertexDecision.NarrowBoxes
import VertexDecision.NarrowTransfer

noncomputable section
namespace VertexDecision.Narrow
open Flare Branches

theorem terminal_bounds {D h : ℝ} (big : 10000 ≤ D) (lo : 1 ≤ h) (hi : h ≤ 2)
    {S : Set V2} (cv : Convex ℝ S) (p0 : 0 ∈ S) (pd : d ∈ S) (pw : w ∈ S)
    (pe : (D,h) ∈ S) : Bounds S := by
  let k := 2*D-26926/25000*h
  have kp : 0 < k := by unfold k; linarith
  let a := (5*h+37/500*D)/k
  let b := (10+37/500*(26926/25000))/k
  have pa : 0 < a := div_pos (by linarith) kp
  have pb : 0 < b := div_pos (by norm_num) kp
  have t := add_pos pa pb
  have up : a+b ≤ 1 := by
    unfold a b
    rw [← add_div,div_le_one kp]
    unfold k
    linarith
  have v := cv pw pe (div_nonneg pa.le t.le) (div_nonneg pb.le t.le)
    (by rw [← add_div,div_self t.ne'])
  have q := cv v p0 t.le (sub_nonneg.mpr up) (by ring)
  rw [smul_zero,add_zero,smul_add,smul_smul,smul_smul,
    mul_div_cancel₀ _ t.ne',mul_div_cancel₀ _ t.ne'] at q
  have eq : a • w + b • ((D,h):V2) = tipCorner := by
    apply Prod.ext <;> simp [tipCorner,w,a,b] <;> field_simp <;> unfold k <;> ring
  exact ⟨pd,pw,eq ▸ q⟩

structure FreeRow (a : ℕ → Turn) (f : ℕ → Bool) (r : ℕ → ℝ)
    (S : ℕ → Set V2) (m : ℕ) : Prop where
  range : ∀ i, i ≤ m → 0 < r i ∧ r i ≤ 1/50
  pins : ∀ i, i ≤ m → Pin (r i) (f i) (a i)
  ends : ∀ i, i < m → 0 ∈ S i ∧ Bounds (S i)
  apart : ∀ i, i < m → AnyPair (a i) (a (i+1)) (f i) (f (i+1)) (r i) (S i)

variable {a b : ℕ → Turn} {f g : ℕ → Bool} {r q : ℕ → ℝ}
    {S T : ℕ → Set V2} {m : ℕ}

theorem FreeRow.direct (h : FreeRow a f r S (m+1)) : ∀ i, i ≤ m+1 → f i = false := by
  have c (i) (e : i ≤ m+1) := pin_close (h.range i e).1 (h.range i e).2 (h.pins i e)
  have d (i) (e : i < m+1) :=
    hands (h.ends i e).2 (c i e.le) (c (i+1) e) (h.apart i e)
  intro i e
  rcases e.eq_or_lt with rfl|lt
  · exact (d m (by omega)).2
  exact (d i lt).1

theorem FreeRow.mounted (h : FreeRow a f r S (m+1)) : MountedRow a r S (m+1) := by
  refine ⟨h.range,?_,?_,?_⟩
  · intro i hi
    have p := h.pins i hi
    rw [h.direct i hi] at p
    exact p
  · intro i hi
    obtain ⟨p,e,k,_⟩ := h.ends i hi
    exact ⟨p,e,k⟩
  intro i hi
  have p := h.apart i hi
  rw [h.direct i hi.le,h.direct (i+1) hi] at p
  exact p

theorem two_rows (left : FreeRow a f r S (m+1)) (right : FreeRow b g q T (m+1))
    {L : ℝ} (big : 10000 ≤ L) {t : Turn} (coarse : 99/100 ≤ t.c)
    {flip : Bool} (h : receive L flip (a (m+1)) (b (m+1)) t) :
    (∀ i, i ≤ m+1 → f i = false ∧ g i = false) ∧
    flip = false ∧ ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      9 * |(t.c-1)*x + t.s*y| < (1/2 : ℝ) ^ (2 ^ (m+2) : ℕ) :=
  ⟨fun i hi => ⟨left.direct i hi,right.direct i hi⟩,transmit left.mounted right.mounted big coarse h⟩

end VertexDecision.Narrow
