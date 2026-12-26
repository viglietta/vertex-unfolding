import VertexDecision.OrientedSphereRank

noncomputable section
namespace VertexDecision.Direction.Flux
open Flare Relation
open scoped Classical

variable {V F : Type} {u : F → V → Prop} {a : V → V → Prop}

private theorem pair_sum {X : Type} [Fintype X] {i j : X}
    (n : i ≠ j) (z : X → ℝ) (rest : ∀ x, x ≠ i → x ≠ j → z x = 0) :
    (∑ x, z x) = z i + z j := by
  have e : (∑ x ∈ ({i,j} : Finset X), z x) = ∑ x, z x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    exact rest x hx.1 hx.2
  rw [← e,Finset.sum_insert (by simp [n]),Finset.sum_singleton]

variable [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
  (h : PolyhedralSphere s p u a) (b : Flux u a)

include h

theorem balanced (f : F) (i : V) : (∑ j, b.value f i j) = 0 := by
  by_cases fi : u f i
  · obtain ⟨j,k,n,e⟩ := h.twoSides _ _ fi
    have m := (e j).mpr (.inl rfl)
    have l := (e k).mpr (.inr rfl)
    rw [pair_sum n (b.value f i) _]
    · rw [b.turn n m.1 l.1 fi m.2 l.2,neg_add_cancel]
    exact fun x xj xk => b.off _ _ _ fun w =>
      ((e x).mp ⟨w.1,w.2.2⟩).elim xj xk
  exact Finset.sum_eq_zero (fun _ _ => b.off _ _ _ (fun w => fi w.2.1))

theorem total_balanced (z : F → ℝ) (i : V) : (∑ j, b.total z i j) = 0 := by
  unfold total
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun f _ => by rw [← Finset.mul_sum,b.balanced h,mul_zero]

theorem constant {l : V → ℝ} {z : F → ℝ} (eq : ∀ i j, a i j → l i - l j + b.total z i j = 0)
    (r : V) (root : l r = 0) : l = 0 := by
  obtain ⟨m,_,top⟩ := Finset.exists_max_image Finset.univ l ⟨r,Finset.mem_univ _⟩
  have run (i : V) (q : ReflTransGen a m i) : l i = l m := by
    induction q with
    | refl => rfl
    | @tail j k _ e ih =>
      have low (y : V) (_ : y ∈ Finset.univ) : b.total z j y ≤ 0 := by
        by_cases w : a j y
        · linarith only [eq j y w,top y (Finset.mem_univ _),ih]
        have zero : b.total z j y = 0 := Finset.sum_eq_zero (fun _ _ => by
          rw [b.off _ _ _ (fun t => w t.1),mul_zero])
        exact zero.le
      have stop := (Finset.sum_eq_zero_iff_of_nonpos low).mp
        (b.total_balanced h z j) k (Finset.mem_univ _)
      linarith only [eq j k e,stop,ih]
  funext i
  exact (run i (h.connected m i)).trans ((run r (h.connected m r)).symm.trans root)

theorem paired {z : F → ℝ} (zero : ∀ i j, a i j → b.total z i j = 0)
    {f g : F} {i j : V} (n : f ≠ g) (ij : a i j)
    (fi : u f i) (fj : u f j) (gi : u g i) (gj : u g j) :
    z f * b.value f i j = -(z g * b.value g i j) := by
  have eq := zero i j ij
  unfold total at eq
  rw [pair_sum n] at eq
  · exact eq_neg_of_add_eq_zero_left eq
  intro x xf xg
  rw [b.off _ _ _ _,mul_zero]
  intro w
  obtain ⟨l,r,_,e⟩ := h.closed _ _ ij
  have t := (e f).mp ⟨fi,fj⟩
  have v := (e g).mp ⟨gi,gj⟩
  have y := (e x).mp w.2
  grind

theorem weights : ∃ z : F → ℝ, (∀ f, z f ≠ 0) ∧ ∀ i j, a i j → b.total z i j = 0 := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V from lt_of_lt_of_le (by decide) h.size)
  obtain ⟨x,n,v,k⟩ := b.kernel h r
  have eq := b.constant h k r v
  have zero : ∀ i j, a i j → b.total x.2 i j = 0 := by
    intro i j ij
    have z := k i j ij
    rw [eq] at z
    simpa using z
  refine ⟨x.2,?_,zero⟩
  intro f bad
  apply n
  apply Prod.ext eq
  funext g
  apply dual_induction h (P:=fun j => x.2 j = 0) bad _ g
  intro l t i j ij li lj ti tj z
  by_cases e : l = t
  · exact e ▸ z
  have q := b.paired h zero e ij li lj ti tj
  rw [z,zero_mul,eq_comm,neg_eq_zero] at q
  exact (mul_eq_zero.mp q).resolve_right (b.on ij ti tj)

include b in
theorem direction : Nonempty (Direction u a) := by
  obtain ⟨z,ne,zero⟩ := b.weights h
  have sign {f : F} {i j : V} (ij : a i j) (fi : u f i) (fj : u f j)
      {x : ℝ} (e : z f * b.value f i j = -x) :
      0 < z f * b.value f i j ↔ ¬ 0 < x := by
    have n := mul_ne_zero (ne f) (b.on ij fi fj)
    rcases n.lt_or_gt with q|q <;> constructor <;> intro k <;> linarith
  refine ⟨⟨fun f i j => 0 < z f * b.value f i j,?_,?_,?_⟩⟩
  · intro f i j ij fi fj
    exact sign ij fi fj (by rw [b.skew f i j ij,mul_neg])
  · intro f g i j n ij fi fj gi gj
    exact sign ij fi fj (b.paired h zero n ij fi fj gi gj)
  intro f i j k n ij ik fi fj fk
  exact sign ij fi fj (by rw [b.turn n ij ik fi fj fk,mul_neg])

end VertexDecision.Direction.Flux
