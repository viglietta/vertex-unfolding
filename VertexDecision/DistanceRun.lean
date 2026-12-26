import VertexDecision.SourceCost

noncomputable section
namespace VertexDecision.RealSystem.Circuit
open ETR

variable {A : Type} {x : A → ℝ} {a b B D : ℝ} {c d : Circuit A}

def Limited (c : Circuit A) (x : A → ℝ) (a B : ℝ) :=
  |a| ≤ B ∧ ∃ w : c.Var → ℝ, Solves c.rows (Sum.elim x w) ∧
    Sum.elim x w c.out = a ∧ Bounded w B

theorem Limited.weaken (h : c.Limited x a B) (le : B ≤ D) : c.Limited x a D := by
  obtain ⟨p,w,h,e,r⟩ := h
  exact ⟨p.trans le,w,h,e,fun i => (r i).trans le⟩

theorem limited_var (i : A) (h : |x i| ≤ B) : (var i).Limited x (x i) B :=
  ⟨h,Empty.elim,fun _ e => (List.not_mem_nil e).elim,rfl,fun i => nomatch i⟩

theorem limited_zero (h : 0 ≤ B) : zero.Limited x 0 B :=
  ⟨by simpa using h,fun _ => 0,by intro g e; rcases List.mem_singleton.mp e with rfl; exact zero_add _,
    rfl,fun _ => by simpa using h⟩

theorem limited_one (h : 1 ≤ B) : one.Limited x 1 B :=
  ⟨by simpa using h,fun _ => 1,by intro g e; rcases List.mem_singleton.mp e with rfl; rfl,
    rfl,fun _ => by simpa using h⟩

theorem limited_choose (h : |a| ≤ B) : choose.Limited x a B :=
  ⟨h,fun _ => a,fun _ e => (List.not_mem_nil e).elim,rfl,fun _ => h⟩

theorem Limited.unary (h : c.Limited x a B) (o : Op) (le : |o.eval a a| ≤ B) :
    (c.unary o).Limited x (o.eval a a) B := by
  obtain ⟨_,w,h,rfl,p⟩ := h
  let f := Sum.map (id : A → A) (@some c.Var)
  have comp (w : Option c.Var → ℝ) :
      Sum.elim x w ∘ f = Sum.elim x (w ∘ some) := by funext i; cases i <;> rfl
  have iff (w : Option c.Var → ℝ) :
      Solves (c.unary o).rows (Sum.elim x w) ↔
        o.eval (Sum.elim x (w ∘ some) c.out) (Sum.elim x (w ∘ some) c.out) = w none ∧
        Solves c.rows (Sum.elim x (w ∘ some)) := by
    change (∀ g ∈ o.rel (f c.out) (f c.out) (.inr none) :: c.rows.map (Gate.rename f),
      g.holds (Sum.elim x w)) ↔ _
    rw [List.forall_mem_cons,o.ok]
    rw [← comp]
    exact and_congr Iff.rfl (rename_iff _ _ _)
  let z := o.eval (Sum.elim x w c.out) (Sum.elim x w c.out)
  refine ⟨le,fun i => i.elim z w,(iff _).mpr ⟨rfl,h⟩,rfl,?_⟩
  rintro (_|i)
  · exact le
  exact p i

theorem Limited.binary (h : c.Limited x a B) (k : d.Limited x b B)
    (o : Op) (le : |o.eval a b| ≤ B) : (c.binary d o).Limited x (o.eval a b) B := by
  obtain ⟨_,u,h,rfl,p⟩ := h
  obtain ⟨_,v,k,rfl,q⟩ := k
  let a := fun w : Option (c.Var ⊕ d.Var) → ℝ => w ∘ some ∘ Sum.inl
  let b := fun w : Option (c.Var ⊕ d.Var) → ℝ => w ∘ some ∘ Sum.inr
  have iff (w : Option (c.Var ⊕ d.Var) → ℝ) :
      Solves (c.binary d o).rows (Sum.elim x w) ↔
        o.eval (Sum.elim x (a w) c.out) (Sum.elim x (b w) d.out) = w none ∧
        Solves c.rows (Sum.elim x (a w)) ∧ Solves d.rows (Sum.elim x (b w)) := by
    have la : Sum.elim x (a w) = Sum.elim x w ∘ left c d := by funext i; cases i <;> rfl
    have rb : Sum.elim x (b w) = Sum.elim x w ∘ right c d := by funext i; cases i <;> rfl
    rw [la,rb]
    change (∀ g ∈ o.rel (left c d c.out) (right c d d.out) (.inr none) ::
      (c.rows.map (Gate.rename (left c d)) ++ d.rows.map (Gate.rename (right c d))),
      g.holds (Sum.elim x w)) ↔ _
    rw [List.forall_mem_cons,o.ok]
    exact and_congr Iff.rfl ((join_iff _ _ _).trans
      (and_congr (rename_iff _ _ _) (rename_iff _ _ _)))
  let z := o.eval (Sum.elim x u c.out) (Sum.elim x v d.out)
  refine ⟨le,fun i => i.elim z (Sum.elim u v),(iff _).mpr ⟨rfl,h,k⟩,rfl,?_⟩
  rintro (_|i|j)
  · exact le
  · exact p i
  exact q j

theorem limited_number (n : ℕ) (h : (n:ℝ) ≤ B) : (number n).Limited x n B := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [number]
    split
    · subst n; rw [Nat.cast_zero] at h ⊢; exact limited_zero h
    · have prev := ih (n/2) (by omega)
        ((Nat.cast_le.mpr (show n/2 ≤ n by omega)).trans h)
      have e : ((n/2:ℕ):ℝ) + (n/2:ℕ) ≤ (n:ℝ) := by exact_mod_cast (by omega : n/2+n/2 ≤ n)
      have half := prev.unary .add (by rw [Op.eval,abs_of_nonneg (by positivity)]; exact e.trans h)
      split
      · have eq : ((n/2:ℕ):ℝ) + (n/2:ℕ) = (n:ℝ) := by exact_mod_cast (by omega : n/2+n/2 = n)
        rwa [Op.eval,eq] at half
      · have eq : ((n/2:ℕ):ℝ) + (n/2:ℕ) + 1 = (n:ℝ) := by
          exact_mod_cast (by omega : n/2+n/2+1 = n)
        have one := limited_one (x:=x) (B:=B) (by linarith [Nat.cast_nonneg (α:=ℝ) (n/2)])
        have next := half.binary one .add (by
          simp only [Op.eval,eq,Nat.abs_cast]; exact h)
        simpa only [Op.eval,eq] using next

theorem limited_integer (n : ℤ) (h : |(n:ℝ)| ≤ B) : (integer n).Limited x n B := by
  cases n with
  | ofNat n =>
    change |((n:ℤ):ℝ)| ≤ B at h
    rw [Int.cast_natCast,Nat.abs_cast] at h
    change (number n).Limited x ((n:ℤ):ℝ) B
    rw [Int.cast_natCast]
    exact limited_number n h
  | negSucc n =>
    have e : ((Int.negSucc n:ℤ):ℝ) = 0-((n+1:ℕ):ℝ) := by simp
    rw [e] at h
    rw [integer,e]
    have u := limited_zero (x:=x) ((abs_nonneg _).trans h)
    have v := limited_number (x:=x) (n+1) (B:=B) (by simpa only [zero_sub,abs_neg,Nat.abs_cast] using h)
    exact u.binary v .sub h

end VertexDecision.RealSystem.Circuit
