import VertexDecision.HeightMeter

namespace VertexDecision.Cap.Patch.Select
open DiskSection.Alg Flare

def Script.limit (p : Script) (n : ℕ) :=
  p.side.n ≤ n ∧ p.toward.n ≤ n ∧ p.u.n ≤ n ∧ p.v.n ≤ n ∧
  p.w.n ≤ n ∧ p.x.n ≤ n ∧ p.y.n ≤ n ∧ p.z.n ≤ n

theorem Script.limit_mono {p : Script} {m n : ℕ} (g : p.limit m) (e : m ≤ n) :
    p.limit n := by unfold limit at *;omega

theorem run_limit (f : Input) (s : List ℚ) : (f.run s).limit (s.length+6) := by
  simp only [Script.limit,Input.run,Input.sideCut,fresh,List.length_cons,List.length_nil]
  omega

theorem batch_limit {I : Type} [DecidableEq I] (F : I → Input) (s : List ℚ)
    (steps : List I) (i : I) : (batch F s steps i).limit (s.length+5*steps.length+6) := by
  induction steps with
  | nil => simpa [batch] using run_limit (F i) s
  | cons j t ih =>
    rw [batch]
    by_cases eq : i = j
    · subst j
      rw [Function.update_self]
      apply Script.limit_mono (run_limit _ _)
      rw [banned_length,List.length_cons]
      omega
    rw [Function.update_of_ne eq]
    exact Script.limit_mono ih (by rw [List.length_cons];omega)

namespace Meter
variable {n : ℕ}

theorem count {x : ℕ} (a : x ≤ n) : Sized n (Q.read x) := by
  apply Sized.leaf
  rw [Rat.cast_natCast]
  exact (SmallRat.count x).mono a

theorem fraction_sized {t : Cut} (a : t.n ≤ n) : Sized n (fraction t) :=
  ((count (t.i.isLt.le.trans a)).add Sized.one).div ((count a).add Sized.one)

theorem blend_sized {x y r : Q} (a : Sized n x) (b : Sized n y) (c : Sized n r) :
    Sized n (blend x y r) := ((Sized.one.sub c).mul a).add (c.mul b)

theorem candidate_peak {x y : ℚ} {t : Cut} (a : SmallRat n (x:ℝ)) (b : SmallRat n (y:ℝ))
    (c : t.n ≤ n) : (candidate x y t).peak ≤ 2^(21*(n+16)) :=
  (blend_sized (Sized.leaf a) (Sized.leaf b) (fraction_sized c)).peak

theorem avg_sized {x y : SpaceQ} {r : Q} (a : Sized3 n x) (b : Sized3 n y) (c : Sized n r) :
    Sized3 n (avg x y r) :=
  ⟨blend_sized a.1 b.1 c,blend_sized a.2.1 b.2.1 c,blend_sized a.2.2 b.2.2 c⟩

structure PatchLimit (g : PatchUnit) (n : ℕ) : Prop where
  a : SmallRat3 n (embed g.base.a)
  b : SmallRat3 n (embed g.base.b)
  c : SmallRat3 n (embed g.base.c)
  z : SmallRat n (g.z:ℝ)
  curve : SmallRat n (g.r:ℝ)
  limit : g.script.limit n

variable {g : PatchUnit} (e : PatchLimit g n)
include e

theorem PatchLimit.apexSum : Sized3 n (apex g) := by
  have s := avg_sized (avg_sized (Sized3.leaf e.a) (Sized3.leaf e.b) (fraction_sized e.limit.1))
    (Sized3.leaf e.c) (fraction_sized e.limit.2.1)
  exact ⟨s.1,s.2.1,Sized.leaf e.z⟩

theorem PatchLimit.rawSum (i : Knot) : Sized3 n (raw g i) := by
  have u : Sized3 n (left g) :=
    avg_sized e.apexSum (Sized3.leaf e.a) (fraction_sized e.limit.2.2.1)
  have v : Sized3 n (right g) :=
    avg_sized e.apexSum (Sized3.leaf e.b) (fraction_sized e.limit.2.2.2.1)
  have q (c : Cut) (h : c.n ≤ n) : Sized n (next g c) := by
    unfold next
    split
    · exact Sized.leaf e.curve
    exact fraction_sized h
  have d := e.limit.2.2.2.2
  have w : Sized3 n (lower g) := avg_sized e.apexSum (Sized3.leaf e.c) (q _ d.1)
  rcases i with j|m
  · rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
    · exact Sized3.leaf e.a
    · exact Sized3.leaf e.b
    exact Sized3.leaf e.c
  rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) m with rfl|rfl|rfl|rfl|rfl
  · exact avg_sized w u (fraction_sized d.2.1)
  · exact u
  · exact avg_sized w (Sized3.leaf e.c) (q _ d.2.2.2)
  · exact v
  exact avg_sized w v (fraction_sized d.2.2.1)

def peaks (x : SpaceQ) := max x.1.peak (max x.2.1.peak x.2.2.peak)

theorem PatchLimit.clip_peak {d : ℚ} (a : SmallRat n (d:ℝ)) (m : Row) (i : Fin 3) :
    peaks (clip g d m i) ≤ 2^(833*(n+16)) := by
  apply Sized3.peak _ (clip_ok g d m i).2
  apply avg_sized (e.rawSum _) (e.rawSum _)
  apply Sized.mul _ (Sized.leaf a)
  split
  · exact Sized.leaf e.curve
  exact Sized.one

end Meter
end VertexDecision.Cap.Patch.Select
