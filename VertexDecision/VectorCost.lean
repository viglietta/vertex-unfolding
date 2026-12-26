import VertexDecision.RatCost

noncomputable section
namespace VertexDecision
open Flare
open scoped Classical

variable {n m : ℕ} {x y : ℝ}

namespace SmallRat

theorem min (a : SmallRat n x) (b : SmallRat n y) : SmallRat n (min x y) := by
  rcases le_total x y with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]

theorem max (a : SmallRat n x) (b : SmallRat n y) : SmallRat n (max x y) := by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]

theorem prod {I : Type} {f : I → ℝ} (s : Finset I) (a : ∀ i ∈ s, SmallRat n (f i)) :
    SmallRat (n*s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp; exact one _
  | @insert x s e ih =>
    rw [Finset.card_insert_of_notMem e,Finset.prod_insert e,Nat.mul_succ,Nat.add_comm]
    exact (a x (Finset.mem_insert_self _ _)).mul (ih (fun i t => a i (Finset.mem_insert_of_mem t)))

theorem gap_lt (a : SmallRat n x) (b : SmallRat m y) (h : x < y) :
    x + (2^(m+n+1):ℝ)⁻¹ ≤ y := by
  have t := (b.sub a).gap (sub_pos.mpr h).ne'
  rw [abs_of_pos (sub_pos.mpr h)] at t
  linarith

end SmallRat

namespace SmallRat2
variable {p q : V2}

theorem mono (a : SmallRat2 n p) (e : n ≤ m) : SmallRat2 m p :=
  ⟨a.1.mono e,a.2.mono e⟩

theorem zero (n : ℕ) : SmallRat2 n 0 := ⟨SmallRat.zero n,SmallRat.zero n⟩

theorem add (a : SmallRat2 n p) (b : SmallRat2 m q) : SmallRat2 (n+m+1) (p+q) :=
  ⟨a.1.add b.1,a.2.add b.2⟩

theorem sub (a : SmallRat2 n p) (b : SmallRat2 m q) : SmallRat2 (n+m+1) (p-q) :=
  ⟨a.1.sub b.1,a.2.sub b.2⟩

theorem neg (a : SmallRat2 n p) : SmallRat2 n (-p) := ⟨a.1.neg,a.2.neg⟩

theorem smul (a : SmallRat2 n p) (b : SmallRat m x) : SmallRat2 (m+n) (x • p) :=
  ⟨b.mul a.1,b.mul a.2⟩

theorem dot (a : SmallRat2 n p) (b : SmallRat2 m q) : SmallRat (n+m+(n+m)+1) (dot2 p q) :=
  (a.1.mul b.1).add (a.2.mul b.2)

theorem sq (a : SmallRat2 n p) : SmallRat (4*n+1) (sq2 p) :=
  (a.dot a).mono (by omega)

theorem sum {I : Type} {f : I → V2} (s : Finset I) (a : ∀ i ∈ s, SmallRat2 n (f i)) :
    SmallRat2 ((n+1)*s.card) (∑ i ∈ s, f i) := by
  unfold SmallRat2
  rw [Prod.fst_sum,Prod.snd_sum]
  exact ⟨SmallRat.sum s (fun i t => (a i t).1),SmallRat.sum s (fun i t => (a i t).2)⟩

end SmallRat2

namespace SmallRat3
variable {p q : V3}

theorem mono (a : SmallRat3 n p) (e : n ≤ m) : SmallRat3 m p :=
  ⟨a.1.mono e,a.2.mono e⟩

theorem zero (n : ℕ) : SmallRat3 n 0 := ⟨SmallRat.zero n,SmallRat2.zero n⟩

theorem add (a : SmallRat3 n p) (b : SmallRat3 m q) : SmallRat3 (n+m+1) (p+q) :=
  ⟨a.1.add b.1,a.2.add b.2⟩

theorem sub (a : SmallRat3 n p) (b : SmallRat3 m q) : SmallRat3 (n+m+1) (p-q) :=
  ⟨a.1.sub b.1,a.2.sub b.2⟩

theorem neg (a : SmallRat3 n p) : SmallRat3 n (-p) := ⟨a.1.neg,a.2.neg⟩

theorem smul (a : SmallRat3 n p) (b : SmallRat m x) : SmallRat3 (m+n) (x • p) :=
  ⟨b.mul a.1,b.mul a.2.1,b.mul a.2.2⟩

theorem sum {I : Type} {f : I → V3} (s : Finset I) (a : ∀ i ∈ s, SmallRat3 n (f i)) :
    SmallRat3 ((n+1)*s.card) (∑ i ∈ s, f i) := by
  unfold SmallRat3
  rw [Prod.fst_sum,Prod.snd_sum]
  exact ⟨SmallRat.sum s (fun i t => (a i t).1),SmallRat2.sum s (fun i t => (a i t).2)⟩

theorem input {V : Type} {pos : V → V3} (a : ∀ x, SmallRat3 n (pos x)) :
    ∃ p : Dilation.Input V, Dilation.positions p = pos ∧
      ∀ i k, |(p i k).num| ≤ 2^n ∧ (p i k).den ≤ 2^n := by
  choose x hx bx using fun i => (a i).1.fraction
  choose y hy boundY using fun i => (a i).2.1.fraction
  choose z hz bz using fun i => (a i).2.2.fraction
  let p (i : V) (k : Fin 3) := if k=0 then x i else if k=1 then y i else z i
  refine ⟨p,?_,?_⟩
  · funext i
    exact Prod.ext (hx i) (Prod.ext (hy i) (hz i))
  · intro i k
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) k with rfl|rfl|rfl
    · exact bx i
    · exact boundY i
    · exact bz i

end SmallRat3
end VertexDecision
