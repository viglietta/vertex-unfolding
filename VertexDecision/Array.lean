import Flare.Layout
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace VertexDecision.Array

inductive Equation (V : Type)
  | one (x : V)
  | add (x y z : V)
  | inv (x y : V)

variable {V I : Type}

def Equation.holds (X : V → ℝ) : Equation V → Prop
  | .one i => X i = 1
  | .add i j k => X i + X j = X k
  | .inv i j => X i * X j = 1

def Satisfiable (E : I → Equation V) :=
  ∃ X : V → ℝ, (∀ i, 1/2 ≤ X i ∧ X i ≤ 2) ∧ ∀ j, (E j).holds X

abbrev Axis (V I : Type) := V ⊕ (I × Fin 3)

theorem length [Fintype V] [Fintype I] :
    Fintype.card (Axis V I) = Fintype.card V + 3 * Fintype.card I := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm]

structure Block where
  a : ℝ
  b : ℝ
  c : ℝ
  r : ℝ
  s : ℝ
  t : ℝ

def Block.small (z : Block) (k : ℝ) :=
  |z.a| ≤ 4*k ∧ |z.b| ≤ 4*k ∧ |z.c| ≤ 4*k ∧
  |z.r| ≤ 4*k ∧ |z.s| ≤ 4*k ∧ |z.t| ≤ 4*k

def bars (k a b t : ℝ) :=
  a^2 + (100+t)^2 = 100^2 + k^2 ∧ b^2 + (100+t)^2 = 100^2

def Equation.test (k : ℝ) (u v : V → ℝ) (z : Block) : Equation V → Prop
  | .one i => u i = k
  | .add i j l => z.a = v i ∧ z.b = v j ∧ z.r = u l ∧ z.a + z.b = z.r
  | .inv i j => z.r = u i ∧ z.c = v j ∧ z.a + z.b = z.r ∧
      z.a = z.s ∧ z.b + z.c = z.s ∧ bars k z.a z.b z.t

private theorem inv_sound (k a b t x y : ℝ) (hk : 0 < k)
    (p : a + b = k*x) (q : b + k*y = a) (len : bars k a b t) : x*y = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hk.ne')
  calc
    k^2*(x*y) = (k*x)*(k*y) := by ring
    _ = (a+b)*(a-b) := by rw [← p, show k*y = a-b by linarith]
    _ = k^2*1 := by unfold bars at len; nlinarith [len.1,len.2]

theorem sound {k : ℝ} (hk : 0 < k) {X : V → ℝ} {z : Block} {q : Equation V}
    (ht : q.test k (fun i => k * X i) (fun i => k * X i) z) : q.holds X := by
  cases q with
  | one i =>
    simp only [Equation.test] at ht
    exact mul_left_cancel₀ hk.ne' (ht.trans (mul_one _).symm)
  | add i j l =>
    obtain ⟨a,b,r,e⟩ := ht
    change X i + X j = X l
    apply mul_left_cancel₀ hk.ne'
    dsimp only at a b r
    rw [mul_add,← a,← b,← r,e]
  | inv i j =>
    obtain ⟨r,c,e,a,b,len⟩ := ht
    dsimp only at c
    exact inv_sound k z.a z.b z.t (X i) (X j) hk (e.trans r)
      (by rw [← c,b,a]) len

theorem shared_row {a b k : ℝ} (hk : 0 < k) (ko : k ≤ 1)
    (bd : |b| ≤ k) (dif : a^2-b^2 = k^2) :
    ∃ t, |t| ≤ k^2 ∧ bars k a b t := by
  have small := (sq_le_sq.mpr (bd.trans (le_abs_self k)))
  have sq : k^2 ≤ 1 := by nlinarith
  have pos : 0 ≤ 100^2 - b^2 := by linarith
  let h := Real.sqrt (100^2-b^2)
  have len : h^2 = 100^2-b^2 := Real.sq_sqrt pos
  have hp : 0 ≤ h := Real.sqrt_nonneg _
  have hu : h ≤ 100 := by nlinarith
  have hl : 100-h ≤ k^2 := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hu)]
  refine ⟨h-100,abs_le.mpr ⟨by linarith,by nlinarith⟩,?_⟩
  unfold bars
  rw [show 100+(h-100) = h by ring,len]
  constructor <;> linarith

theorem complete {X : V → ℝ} {k : ℝ} (hk : 0 < k) (ko : k ≤ 1)
    (rangeX : ∀ i, 1/2 ≤ X i ∧ X i ≤ 2) {q : Equation V} (sat : q.holds X) :
    ∃ z, z.small k ∧ q.test k (fun i => k * X i) (fun i => k * X i) z := by
  have lim (i : V) : 0 ≤ k*X i ∧ k*X i ≤ 2*k := by
    obtain ⟨lo,hi⟩ := rangeX i
    constructor <;> nlinarith
  cases q with
  | one i =>
    change X i = 1 at sat
    refine ⟨⟨0,0,0,0,0,0⟩,?_,?_⟩
    · simp only [Block.small,abs_zero]; (repeat' apply And.intro) <;> linarith
    · simp [Equation.test,sat]
  | add i j l =>
    change X i + X j = X l at sat
    refine ⟨⟨k*X i,k*X j,0,k*X l,0,0⟩,?_,rfl,rfl,rfl,?_⟩
    · simp only [Block.small,abs_le]; (repeat' apply And.intro) <;> linarith [lim i,lim j,lim l]
    · change k*X i+k*X j=k*X l
      rw [← mul_add,sat]
  | inv i j =>
    change X i * X j = 1 at sat
    let a := (k*X i + k*X j)/2
    let b := (k*X i - k*X j)/2
    have bd : |b| ≤ k := abs_le.mpr (by dsimp [b]; constructor <;> linarith [lim i,lim j])
    have dif : a^2-b^2 = k^2 := by
      dsimp [a,b]
      linear_combination k^2 * sat
    obtain ⟨t,small,len⟩ := shared_row hk ko bd dif
    have tk : |t| ≤ 4*k := by nlinarith
    have ak : |a| ≤ 4*k := abs_le.mpr (by dsimp [a]; constructor <;> linarith [lim i,lim j])
    refine ⟨⟨a,b,k*X j,k*X i,a,t⟩,?_,rfl,rfl,?_,rfl,?_,len⟩
    · exact ⟨ak,by linarith,abs_le.mpr (by constructor <;> linarith [lim j]),
        abs_le.mpr (by constructor <;> linarith [lim i]),ak,tk⟩
    · change a+b=k*X i
      dsimp [a,b]; ring
    · change b+k*X j=a
      dsimp [a,b]; ring

def blockAt (x y : Axis V I → ℝ) (j : I) : Block :=
  ⟨x (.inr (j,0)),x (.inr (j,1)),x (.inr (j,2)),
   y (.inr (j,0)),y (.inr (j,1)),y (.inr (j,2))⟩

def Grid (E : I → Equation V) (k : ℝ) (x y : Axis V I → ℝ) :=
  (∀ i, k/2 ≤ x (.inl i) ∧ x (.inl i) ≤ 2*k ∧ x (.inl i) = y (.inl i)) ∧
    ∀ j, (E j).test k (x ∘ Sum.inl) (y ∘ Sum.inl) (blockAt x y j)

theorem decode {k : ℝ} {E : I → Equation V} (hk : 0 < k) {x y : Axis V I → ℝ}
    (ok : Grid E k x y) : Satisfiable E := by
  let X (i : V) := x (.inl i)/k
  have mx : x ∘ Sum.inl = fun i => k*X i :=
    funext fun i => (mul_div_cancel₀ _ hk.ne').symm
  have my : y ∘ Sum.inl = fun i => k*X i := by
    rw [← mx]; exact funext fun i => (ok.1 i).2.2.symm
  refine ⟨X, fun i => ⟨(le_div_iff₀ hk).mpr ?_,(div_le_iff₀ hk).mpr (ok.1 i).2.1⟩,?_⟩
  · linarith [(ok.1 i).1]
  · intro j
    have t := ok.2 j
    rw [mx,my] at t
    exact sound hk t

theorem encode {k : ℝ} {E : I → Equation V} (hk : 0 < k) (ko : k ≤ 1)
    (sat : Satisfiable E) :
    ∃ x y, Grid E k x y ∧ ∀ i, |x i| ≤ 4*k ∧ |y i| ≤ 4*k := by
  obtain ⟨X,rx,hx⟩ := sat
  choose z sz hz using fun j => complete hk ko rx (hx j)
  let x : Axis V I → ℝ := Sum.elim (fun i => k*X i)
    (fun p => if p.2 = 0 then (z p.1).a else if p.2 = 1 then (z p.1).b else (z p.1).c)
  let y : Axis V I → ℝ := Sum.elim (fun i => k*X i)
    (fun p => if p.2 = 0 then (z p.1).r else if p.2 = 1 then (z p.1).s else (z p.1).t)
  refine ⟨x,y,⟨?_,hz⟩,?_⟩
  · intro i
    change k/2 ≤ k*X i ∧ k*X i ≤ 2*k ∧ k*X i = k*X i
    obtain ⟨a,b⟩ := rx i
    exact ⟨by nlinarith,by nlinarith,rfl⟩
  · rintro (i|⟨j,w⟩)
    · change |k*X i| ≤ 4*k ∧ |k*X i| ≤ 4*k
      obtain ⟨a,b⟩ := rx i
      rw [and_self,abs_le]; constructor <;> nlinarith
    · have ⟨a,b,c,r,s,t⟩ := sz j
      fin_cases w
      · exact ⟨a,r⟩
      · exact ⟨b,s⟩
      · exact ⟨c,t⟩

theorem reduction (E : I → Equation V) {k : ℝ} (hk : 0 < k) (ko : k ≤ 1) :
    Satisfiable E ↔ ∃ x y, Grid E k x y :=
  ⟨fun h => (encode hk ko h).imp fun _ => Exists.imp fun _ h => h.1,
   by rintro ⟨x,y,h⟩; exact decode hk h⟩

end VertexDecision.Array
