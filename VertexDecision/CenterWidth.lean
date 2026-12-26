import VertexDecision.ProbeWidths

noncomputable section
namespace VertexDecision.Cap.Patch.Select
open DiskSection.Alg Flare

namespace Meter
def distance (a b : Point) := prod (sub b a) (sub b a)

def chosen (a b c : Point) : Pair :=
  if (distance a c).val ≤ (distance a b).val then
    if (distance b c).val ≤ (distance a b).val then middle a b c else middle b c a
  else if (distance b c).val ≤ (distance a c).val then middle c a b else middle b c a

def adjust {k : ℕ} (i : Fin k) (x : Q) (m : ℕ) :=
  x + fraction ⟨k,i⟩ * Q.read (twice m).val

theorem chosen_correct (a b c : Point) :
    out (chosen a b c) = balanced a b c := (best_ok a b c).1

theorem adjust_correct {k : ℕ} (i : Fin k) (a b c : Point) (p : ℕ) :
    let x := chosen a b c
    let j := 2*(8*(24*(p+1))+5)
    let u := adjust i x.1 j
    (u.val,x.2.val) = chooseCenter p i a b c := (centerAt_ok p i a b c).1

variable {n : ℕ}

theorem prod_sized {a b : Pair} (x : Sized n a.1 ∧ Sized n a.2)
    (y : Sized n b.1 ∧ Sized n b.2) : Sized n (prod a b) :=
  (x.1.mul y.1).add (x.2.mul y.2)

theorem sub_sized {a b : Point} (x : SmallRat2 n (cast2 a))
    (y : SmallRat2 n (cast2 b)) : Sized n (sub a b).1 ∧ Sized n (sub a b).2 :=
  ⟨(Sized.leaf x.1).sub (Sized.leaf y.1),(Sized.leaf x.2).sub (Sized.leaf y.2)⟩

theorem distance_peak {a b : Point} (x : SmallRat2 n (cast2 a))
    (y : SmallRat2 n (cast2 b)) : within n (distance a b) := by
  have s := sub_sized y x
  exact (prod_sized s s).peak.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl)))

theorem middle_sized {a b c : Point} (x : SmallRat2 n (cast2 a))
    (y : SmallRat2 n (cast2 b)) (z : SmallRat2 n (cast2 c)) :
    Sized n (middle a b c).1 ∧ Sized n (middle a b c).2 := by
  have v := sub_sized y x
  have t := (prod_sized v (sub_sized z x)).div (prod_sized v v)
  have half : Sized n (Q.read (2:ℚ)⁻¹) := by
    refine ⟨?_,Nat.zero_le _⟩
    rw [Q.reading,Rat.cast_inv,Rat.cast_ofNat,read_cost,one_mul]
    exact SmallRat.two.inv.mono (by omega)
  exact ⟨half.mul ((Sized.leaf z.1).add ((Sized.leaf x.1).add (t.mul v.1))),
    half.mul ((Sized.leaf z.2).add ((Sized.leaf x.2).add (t.mul v.2)))⟩

theorem selected_sized {a b c : Point} (x : SmallRat2 n (cast2 a))
    (y : SmallRat2 n (cast2 b)) (z : SmallRat2 n (cast2 c)) :
    Sized n (chosen a b c).1 ∧ Sized n (chosen a b c).2 ∧ fee (chosen a b c) ≤ 100 := by
  have u {a b c : Point} (x : SmallRat2 n (cast2 a))
      (y : SmallRat2 n (cast2 b)) (z : SmallRat2 n (cast2 c)) :
      Sized n (middle a b c).1 ∧ Sized n (middle a b c).2 ∧ fee (middle a b c) ≤ 100 :=
    ⟨(middle_sized x y z).1,(middle_sized x y z).2,(middle_ok a b c).2⟩
  unfold chosen
  split <;> split
  · exact u x y z
  · exact u y z x
  · exact u z x y
  exact u y z x

theorem adjust_peak {a b c : Point} {k m : ℕ} (x : SmallRat2 n (cast2 a))
    (y : SmallRat2 n (cast2 b)) (z : SmallRat2 n (cast2 c))
    (i : Fin k) (l : k ≤ n) (h : m ≤ n) :
    let v := chosen a b c
    within n (twice m) ∧ within n (adjust i v.1 m) ∧ within n v.2 := by
  let t := chosen a b c
  have w : Sized 0 (twice m) := Sized.one.div (tower_sized _)
  have u : Sized n (Q.read (twice m).val) := by
    apply Sized.leaf
    rw [(twice_ok _).1,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat]
    exact (SmallRat.two.pow _).inv.mono (by simpa using h)
  obtain ⟨f,g,e⟩ := selected_sized x y z
  have r : Sized n (fraction ⟨k,i⟩) := fraction_sized l
  have s : Sized n (adjust i t.1 m) := f.add (r.mul u)
  unfold fee at e
  refine ⟨w.peak.trans (Nat.pow_le_pow_right (by decide) ?_),s.peak.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ?_)),g.peak.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ?_))⟩
  · rw [(twice_ok m).2]
    omega
  · change t.1.cost+(7+1+1)+1 ≤ 833
    unfold t
    omega
  omega

end Meter

variable {V T P I J : Type} {k p levels n : ℕ} [DecidableEq I]
    {q : Recipe V T P I k} {u v : Header V T P} {fixed : J → Cap.Triangle V T P}
    {depth : ℚ} (h : TraceSize q u v fixed p levels depth n)

include h

theorem TraceSize.centers_peak (i : T) :
    let b (j : Fin 3) := q.low (q.base (j,i))
    let f := Meter.chosen (b 0) (b 1) (b 2)
    let m := 2*(8*(24*(p+1))+5)
    (∀ r s, within n (Meter.distance (b r) (b s))) ∧
      within n (Meter.twice m) ∧ within n (Meter.adjust (q.rank i) f.1 m) ∧ within n f.2 :=
  ⟨fun _ _ => Meter.distance_peak (h.origin _) (h.origin _),
    Meter.adjust_peak (h.origin _) (h.origin _) (h.origin _) _ h.index h.shift⟩

end VertexDecision.Cap.Patch.Select
