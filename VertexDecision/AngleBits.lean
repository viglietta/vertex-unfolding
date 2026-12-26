import VertexDecision.AngleSelect

namespace VertexDecision.DiskSection.Angle
open Flare DiskArms Tilt

variable {D : Type} [Fintype D] {u : D → Fin 3 → P3} {m : ℚ} {n a b : ℕ}
    {p q : P3} {t k : ℚ}

theorem intercept_bits (x : SmallRat3 n (real3 p)) (y : SmallRat a t) :
    SmallRat (n+(a+n)+1) (intercept p t:ℝ) := by
  rw [intercept,Rat.cast_sub,Rat.cast_mul]
  exact x.2.1.sub (y.mul x.2.2)

theorem at_bits (x : SmallRat3 n (real3 p)) (y : SmallRat a t) (z : SmallRat b k) :
    SmallRat (b+n+(n+(a+n)+1)+1) (atAngle p t k:ℝ) := by
  rw [atAngle,Rat.cast_add,Rat.cast_mul]
  exact (z.mul x.1).add (intercept_bits x y)

theorem cross_bits (x : SmallRat3 n (real3 p)) (y : SmallRat3 n (real3 q))
    (z : SmallRat a t) : SmallRat (6*n+2*a+4) (cross p q t:ℝ) := by
  simp only [cross,Rat.cast_div,Rat.cast_sub]
  exact (((intercept_bits y z).sub (intercept_bits x z)).div (x.1.sub y.1)).mono (by omega)

theorem limit_bits (m : ℚ) (x : SmallRat n m) (c : Fintype.card D+1 ≤ n) :
    SmallRat (2*n+7) (limit D m:ℝ) := by
  have d : SmallRat 7 120 := by simpa using SmallRat.nat 120 (n:=7) (by decide)
  have e : SmallRat n (slots D) := (slots_cost D).mono (by rw [Nat.card_eq_fintype_card];exact c)
  simp only [limit,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,count_cast]
  exact ((SmallRat.one 0).div ((d.mul x).mul e)).mono (by omega)

theorem event_bits (v : ∀ i j, SmallRat3 n (real3 (u i j))) (c : Fintype.card D+1 ≤ n)
    (e : Entry D) : SmallRat (14*n+16) (event u e:ℝ) := by
  apply (cross_bits (a:=4*n+6) (v _ _) (v _ _) _).mono (by omega)
  rcases e with ⟨x,y,i,j,_|k⟩
  · exact (by rw [Rat.cast_zero];exact SmallRat.zero _ : SmallRat (4*n+6) ((0:ℚ):ℝ))
  change SmallRat _ (split (count D) (k.val+1):ℝ)
  rw [split_cast,count_cast,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
  apply barrier_cost ((slots_cost D).mono (by rw [Nat.card_eq_fintype_card];exact c))
  exact ((SmallRat.count _).add (SmallRat.one 0)).mono (by omega)

theorem events_bits (z : SmallRat n m) (v : ∀ i j, SmallRat3 n (real3 (u i j)))
    (c : Fintype.card D+1 ≤ n) (q : ℚ) (e : q ∈ events m u) :
    SmallRat (14*n+16) q := by
  simp only [events,Finset.mem_insert,Finset.mem_image] at e
  rcases e with rfl|rfl|⟨i,_,rfl⟩
  · exact (limit_bits m z c).mono (by omega)
  · rw [Rat.cast_neg]
    exact (limit_bits m z c).neg.mono (by omega)
  exact event_bits v c _

theorem sample_bits (z : SmallRat n m) (v : ∀ i j, SmallRat3 n (real3 (u i j)))
    (c : Fintype.card D+1 ≤ n) (q : ℚ) (e : q ∈ samples (events m u)) :
    SmallRat (28*n+34) q := by
  rcases Finset.mem_union.mp e with h|h
  · exact (events_bits z v c q h).mono (by omega)
  obtain ⟨a,p,rfl⟩ := Finset.mem_image.mp h
  have h : next (events m u) a ∈ events m u := by
    unfold next
    split
    · next w => exact (Finset.mem_filter.mp (Finset.min'_mem _ w)).1
    exact p
  rw [Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
  exact (((events_bits z v c _ p).add (events_bits z v c _ h)).div SmallRat.two).mono (by omega)

theorem score_bits (u : D → Fin 3 → P3) (c : Fintype.card D+1 ≤ n) (q : ℚ) (i : D) :
    SmallRat n (score u q i) := by
  simp only [score,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
  exact ((SmallRat.count _).add (SmallRat.one 0)).mono (by have := Finset.card_le_univ (below u q i);omega)

theorem check_bits (z : SmallRat n m) (v : ∀ i j, SmallRat3 n (real3 (u i j)))
    (c : Fintype.card D+1 ≤ n) (q : ℚ) (e : q ∈ samples (events m u)) (x : D) :
    let r := split (count D) (score u q x)
    ∀ i a, SmallRat (35*n+42) (atAngle (u i a) r q) ∧
      SmallRat (35*n+42) (atAngle (u i a) 0 q) := by
  intro r i a
  have g : SmallRat (4*n+6) r := by
    rw [show r = _ from rfl,split_cast,count_cast]
    exact barrier_cost ((slots_cost D).mono (by rw [Nat.card_eq_fintype_card];exact c)) (score_bits u c q x)
  have h := sample_bits z v c q e
  exact ⟨(at_bits (v i a) g h).mono (by omega),
    (at_bits (v i a) (by rw [Rat.cast_zero];exact SmallRat.zero 0 : SmallRat 0 ((0:ℚ):ℝ)) h).mono
      (by omega)⟩

end VertexDecision.DiskSection.Angle
