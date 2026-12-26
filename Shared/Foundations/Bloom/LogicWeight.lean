import Bloom.LogicScale

namespace Bloom.Logic
variable {m : Nat} {A : Type}

theorem term_count (t : Test m A) (b : State m A) : (terms t b).length = N t := by
  have h : (pairs m).length = 2*m := by
    suffices ∀ l : List (Fin m), (l.flatMap fun j => [(j,true),(j,false)]).length = 2*l.length by
      simpa only [pairs,List.length_finRange] using this (List.finRange m)
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp [ih]; omega
  simp only [terms,N,List.length_append,List.length_map,h,List.length_cons,List.length_nil]
  omega

private theorem member {I : Type} (xs : List I) (w : I → Nat) (j : I) (hj : j ∈ xs) :
    w j ≤ sumBits xs w (fun _ => true) := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    unfold sumBits at *
    simp only [List.map_cons,List.sum_cons,ite_true] at *
    rcases List.mem_cons.mp hj with rfl|h
    · omega
    · specialize ih h; omega

theorem term_bound (t : Test m A) (b : State m A) :
    ∀ x ∈ terms t b, -M t ≤ x ∧ x ≤ M t := by
  have h := fifth_scale t
  have pos : 0 ≤ M t := by unfold M; omega
  intro x hx
  simp only [terms,List.mem_append,List.mem_map,List.mem_singleton] at hx
  rcases hx with ((⟨i,_,rfl⟩ | rfl) | ⟨i,hi,rfl⟩) | ⟨i,_,rfl⟩
  · cases b.Y i <;> simp [bit] <;> omega
  · cases b.z <;> simp [bit] <;> omega
  · have bound : t.weight (.inr (.inr i)) ≤ K t :=
      Nat.le_trans (member _ (fun j => t.weight (.inr (.inr j))) i hi) (Nat.le_add_left _ _)
    cases b.aux i <;> simp [bit] <;> unfold M <;> omega
  · cases b.X i <;> simp [bit] <;> omega

private def rangeSum (xs : List Int) (i : Nat) :=
  ((xs.zipIdx i).map fun p => ((p.2 : Int)+1)*p.1).sum
private def tri (i n : Nat) : Int := n*((n : Int) + 1 + 2*i)

private theorem tri_step (i n : Nat) :
    tri i (n+1) = 2*((i : Int)+1) + tri (i+1) n := by
  simp only [tri, Int.natCast_add,Int.natCast_one]
  grind

private theorem sums {xs : List Int} {d : Int} (i : Nat) (h : ∀ x ∈ xs, -d ≤ x ∧ x ≤ d) :
    -(tri i xs.length * d) ≤ 2*rangeSum xs i ∧ 2*rangeSum xs i ≤ tri i xs.length*d := by
  induction xs generalizing i with
  | nil => simp [rangeSum,tri]
  | cons x xs ih =>
    obtain ⟨lo,hi⟩ := h x (by simp)
    specialize ih (i+1) (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have pos : 0 ≤ (i : Int)+1 := by omega
    have a := Int.mul_le_mul_of_nonneg_left lo pos
    have b := Int.mul_le_mul_of_nonneg_left hi pos
    rw [Int.mul_neg] at a
    rw [List.length_cons,tri_step,Int.add_mul,Int.mul_assoc]
    simp only [rangeSum,List.zipIdx_cons,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem series_bound {xs : List Int} {d : Int} (pos : 0 < d)
    (h : ∀ x ∈ xs, -d ≤ x ∧ x ≤ d) :
    let n := (xs.length : Int)
    let lim := (10000*((n+1)*(n+1)))*d
    (-lim < 20000*series xs ∧ 20000*series xs < lim) := by
  have main := sums 0 h
  have room : tri 0 xs.length < ((xs.length : Int)+1)*((xs.length : Int)+1) := by
    simp [tri,Int.add_mul]; omega
  have gap := Int.mul_lt_mul_of_pos_right room pos
  dsimp only
  rw [Int.mul_assoc 10000]
  change -(tri 0 xs.length * d) ≤ 2*series xs ∧ _ at main
  unfold rangeSum at main
  unfold series at *
  omega

structure Bounds (t : Test m A) : Prop where
  pos : 1 ≤ t.T
  limit : t.T ≤ K t

variable {t : Test m A} (h : Bounds t)
theorem Graph.bounds {r : Word m → Word m → Prop} {x y} (g : Graph t r x y) :
    Bounds t := ⟨g.positive,g.bounded⟩

theorem H_pos (t : Test m A) : 0 < H t := by
  unfold H sq
  exact Int.mul_pos (by decide) (Int.mul_pos (by omega) (by omega))

include h

theorem big : 100*((K t : Int)+1) < M t := by
  have := fifth_scale t
  obtain ⟨a,b⟩ := h
  unfold M; omega

theorem W_bound (b : State m A) :
    -(H t*M t) < 20000*W t b ∧ 20000*W t b < H t*M t := by
  have large := big h
  have q := series_bound (by omega : 0 < M t) (term_bound t b)
  dsimp only at q
  rw [term_count] at q
  exact q

theorem middle (b : State m A) :
    (0 ≤ J t b ↔ imb b.Y ≤ imb b.X) ∧
    (1000*J t b < -980*(H t*M t) ∨ 980*(H t*M t) < 1000*J t b) := by
  have w := W_bound h b
  have large := big h
  have pos := Int.mul_pos (H_pos t) (by omega : 0 < M t)
  let q := 2*(imb b.X-imb b.Y)+1
  change (0 ≤ H t*M t*q + 20*W t b ↔ _) ∧
    (1000*(H t*M t*q + 20*W t b) < _ ∨ _ < 1000*(H t*M t*q + 20*W t b))
  by_cases e : imb b.Y ≤ imb b.X
  · have lo := Int.mul_le_mul_of_nonneg_left (by unfold q; omega : 1 ≤ q) (Int.le_of_lt pos)
    rw [Int.mul_one] at lo
    omega
  · have hi := Int.mul_le_mul_of_nonneg_left (by unfold q; omega : q ≤ -1) (Int.le_of_lt pos)
    rw [Int.mul_neg,Int.mul_one] at hi
    omega

end Bloom.Logic
