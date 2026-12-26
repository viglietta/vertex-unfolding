import VertexDecision.TrialBits
namespace VertexDecision.DiskSection.Alg
open Flare DiskMap
variable {n m : ℕ} {z : Frame}

structure Frame.DataBits (n : ℕ) (z : Frame) : Prop where
  p : ∀ i, SmallRat3 n (embed (z.p i))
  m : SmallRat n z.m
  q : SmallRat n z.q
  t : SmallRat n z.t
  rank : SmallRat n z.rank

namespace Frame.DataBits

theorem mono (h : DataBits n z) (v : n ≤ m) : DataBits m z :=
  ⟨fun i => (h.p i).mono v,h.m.mono v,h.q.mono v,h.t.mono v,h.rank.mono v⟩

theorem hand (z : Frame) : Sized n z.hand := by
  apply Sized.leaf
  unfold sign
  split
  · rw [Rat.cast_one]; exact SmallRat.one _
  · rw [Rat.cast_neg,Rat.cast_one]; exact (SmallRat.one _).neg

theorem base (h : DataBits n z) (i : Fin 3) : Sized3 n (z.base i) := Sized3.leaf (h.p _)
theorem origin (h : DataBits n z) (i : Index) : Sized3 n (z.origin i) := h.base _

theorem gapE (h : DataBits n z) : Sized n z.E :=
  (hand z).mul ((h.base 1).1.sub (h.base 0).1)
theorem gapF (h : DataBits n z) : Sized n z.F :=
  (hand z).mul ((h.base 2).1.sub (h.base 1).1)
theorem ratio (h : DataBits n z) : Sized n z.h := (h.gapE.div h.gapF).sub Sized.one

theorem slope (h : DataBits n z) : Sized n z.slope :=
  ((h.base 2).2.1.sub (h.base 0).2.1).div (h.gapE.add h.gapF)

theorem offset (h : DataBits n z) : Sized n z.offset :=
  (((h.base 1).2.1.sub (h.base 0).2.1).sub (h.slope.mul h.gapE)).div h.gapE

theorem bias (h : DataBits n z) (j : Fin 4) : Sized n (z.bias j) := by
  have a : Sized n (Q.read 2) := by simpa using Sized.nat (n:=n) 2 (by decide)
  have b : Sized n (Q.read 60) := by simpa using Sized.nat (n:=n) 60 (by decide)
  have q := Sized.leaf h.q
  have u := (((a.mul (Sized.leaf h.rank)).sub q).sub Sized.one).div (a.mul q)
  exact u.add ((Sized.nat j.val (by omega)).div (b.mul q))

private theorem nodes : ∀ i : Index, |(node i).x| ≤ 2^15 ∧
    |(node i).y| ≤ 2^15 ∧ |(node i).rise| ≤ 2^15 := by decide

theorem scale : Sized n (Q.read 3000) := by simpa using Sized.nat (n:=n) 3000 (by decide)

theorem vx (h : DataBits n z) (i : Index) : Sized n (z.vx i) :=
  ((Sized.leaf h.m).mul (Sized.int _ (nodes i).1)).div scale

theorem vy (h : DataBits n z) (j : Fin 4) (i : Index) : Sized n (z.vy j i) :=
  ((h.bias j).add (h.slope.mul (h.vx i))).add
    (((h.offset.mul (Sized.leaf h.m)).mul
      ((Sized.int _ (nodes i).2.1).add ((Sized.int _ (nodes i).2.2).mul h.ratio))).div scale)

theorem panel (h : DataBits n z) (j : Fin 4) (i : Index) {t : ℚ} (r : Sized n (Q.read t)) :
    Sized3 n (z.panel j i t) :=
  (h.origin i).atLevel r ((hand z).mul (h.vx i)) (h.vy j i) (Sized3.grad h.p)

theorem top (h : DataBits n z) (j : Fin 4) (k : Fin 29) {t : ℚ} (r : Sized n (Q.read t)) :
    Sized3 n (z.top j k t) := by
  have v : Sized n (Q.read 200) := by simpa using Sized.nat (n:=n) 200 (by decide)
  exact (h.base 0).atLevel r Sized.zero
    ((h.bias j).add ((Sized.nat k.val (by omega)).div (v.mul (Sized.leaf h.q))))
    (Sized3.grad h.p)

theorem test (h : DataBits n z) (j : Fin 4) (k : Fin 29) (i : Index) {t : ℚ}
    (r : Sized n (Q.read t)) : Sized n (z.panelEval j k t i) := by
  have u := Sized.leaf h.t
  have a := h.panel j i u
  have b := h.panel j (next i) u
  exact (a.orient b (h.top j k r)).add (((a.orient b (h.origin i)).div u).mul (r.sub u))

theorem wall (h : DataBits n z) (j : Fin 4) (i : Index) {xs : List P}
    (p : ∀ x ∈ xs, SmallRat3 n (embed x)) :
    Sized n (detect (z.origin i) (z.origin (next i)) xs (z.panel j i 1)) := by
  let a := z.origin i
  let b := z.origin (next i)
  have x := h.origin i
  have y := h.origin (next i)
  have q := h.panel j i Sized.one
  have w : Sized n (weight a b xs).1 ∧ Sized n (weight a b xs).2 := by
    unfold weight
    split
    · rename_i t e
      have l := Sized3.leaf (p t (List.mem_of_find?_eq_some e))
      exact ⟨x.rise y l,Sized.zero.sub (x.orient y l)⟩
    · exact ⟨Sized.one,Sized.zero⟩
  exact (w.1.mul (x.orient y q)).add (w.2.mul (x.rise y q))

end Frame.DataBits

end VertexDecision.DiskSection.Alg
