import VertexDecision.Twin
import VertexDecision.VectorCost

noncomputable section
namespace VertexDecision
open Flare
open scoped Classical

variable {s : Seeds} {n m N : ℕ} {x y : ℝ}

namespace Twin2
variable {p q p' q' : V2}

theorem fixed (a : SmallRat2 n p) : Twin2 s n p p :=
  ⟨Twin.fixed a.1,Twin.fixed a.2⟩

theorem zero (n : ℕ) : Twin2 s n 0 0 := fixed (SmallRat2.zero n)

theorem add (a : Twin2 s n p p') (b : Twin2 s m q q') : Twin2 s (n+m+1) (p+q) (p'+q') :=
  ⟨a.1.add b.1,a.2.add b.2⟩

theorem sub (a : Twin2 s n p p') (b : Twin2 s m q q') : Twin2 s (n+m+1) (p-q) (p'-q') :=
  ⟨a.1.sub b.1,a.2.sub b.2⟩

theorem neg (a : Twin2 s n p p') : Twin2 s n (-p) (-p') := ⟨a.1.neg,a.2.neg⟩

theorem smul (a : Twin2 s n p p') (b : Twin s m x y) : Twin2 s (m+n) (x • p) (y • p') :=
  ⟨b.mul a.1,b.mul a.2⟩

theorem dot (a : Twin2 s n p p') (b : Twin2 s m q q') :
    Twin s (n+m+(n+m)+1) (dot2 p q) (dot2 p' q') :=
  (a.1.mul b.1).add (a.2.mul b.2)

theorem sq (a : Twin2 s n p p') : Twin s (4*n+1) (sq2 p) (sq2 p') :=
  (a.dot a).mono (by omega)

theorem sum {I : Type} {f g : I → V2} (t : Finset I) (a : ∀ i ∈ t, Twin2 s n (f i) (g i)) :
    Twin2 s ((n+1)*t.card) (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  unfold Twin2
  rw [Prod.fst_sum,Prod.snd_sum,Prod.fst_sum,Prod.snd_sum]
  exact ⟨Twin.sum t (fun i h => (a i h).1),Twin.sum t (fun i h => (a i h).2)⟩

theorem eq (a : Twin2 s n p p') (b : Twin2 s m q q') (h : Agrees s N)
    (e : n+m+1 ≤ N) : p = q ↔ p' = q' := by
  rw [Prod.ext_iff,Prod.ext_iff (x := p') (y := q'),a.1.eq b.1 h e,a.2.eq b.2 h e]

theorem ne (a : Twin2 s n p p') (b : Twin2 s m q q') (h : Agrees s N)
    (e : n+m+1 ≤ N) : p ≠ q ↔ p' ≠ q' := not_congr (a.eq b h e)

end Twin2

namespace Twin3
variable {p q p' q' : V3}

theorem fixed (a : SmallRat3 n p) : Twin3 s n p p :=
  ⟨Twin.fixed a.1,Twin2.fixed a.2⟩

theorem zero (n : ℕ) : Twin3 s n 0 0 := fixed (SmallRat3.zero n)

theorem add (a : Twin3 s n p p') (b : Twin3 s m q q') : Twin3 s (n+m+1) (p+q) (p'+q') :=
  ⟨a.1.add b.1,a.2.add b.2⟩

theorem sub (a : Twin3 s n p p') (b : Twin3 s m q q') : Twin3 s (n+m+1) (p-q) (p'-q') :=
  ⟨a.1.sub b.1,a.2.sub b.2⟩

theorem neg (a : Twin3 s n p p') : Twin3 s n (-p) (-p') := ⟨a.1.neg,a.2.neg⟩

theorem smul (a : Twin3 s n p p') (b : Twin s m x y) : Twin3 s (m+n) (x • p) (y • p') :=
  ⟨b.mul a.1,a.2.smul b⟩

theorem dot (a : Twin3 s n p p') (b : Twin3 s m q q') :
    Twin s (n+m+(n+m)+1+(n+m)+1) (dot3 p q) (dot3 p' q') :=
  ((a.1.mul b.1).add (a.2.1.mul b.2.1)).add (a.2.2.mul b.2.2)

theorem sq (a : Twin3 s n p p') : Twin s (6*n+2) (sq3 p) (sq3 p') :=
  (a.dot a).mono (by omega)

theorem sum {I : Type} {f g : I → V3} (t : Finset I) (a : ∀ i ∈ t, Twin3 s n (f i) (g i)) :
    Twin3 s ((n+1)*t.card) (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  unfold Twin3
  rw [Prod.fst_sum,Prod.snd_sum,Prod.fst_sum,Prod.snd_sum]
  exact ⟨Twin.sum t (fun i h => (a i h).1),Twin2.sum t (fun i h => (a i h).2)⟩

theorem eq (a : Twin3 s n p p') (b : Twin3 s m q q') (h : Agrees s N)
    (e : n+m+1 ≤ N) : p = q ↔ p' = q' := by
  rw [Prod.ext_iff,Prod.ext_iff (x := p') (y := q'),a.1.eq b.1 h e,a.2.eq b.2 h e]

theorem ne (a : Twin3 s n p p') (b : Twin3 s m q q') (h : Agrees s N)
    (e : n+m+1 ≤ N) : p ≠ q ↔ p' ≠ q' := not_congr (a.eq b h e)

end Twin3

end VertexDecision
