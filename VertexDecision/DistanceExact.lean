import VertexDecision.DistanceBox

noncomputable section
namespace VertexDecision.RealSystem.Distance

variable {V : Type} {k : ℕ} {vs : List V} {x : Extra V k → ℝ}

theorem shield_radius (h : sumSquares (shield vs k) x ≤ 1)
    (i : Fin (k+1)) : |x (pot i)| ≤ 3^(i.val+1) := by
  induction i using Fin.induction with
  | zero =>
    have e := residual_small h (g:=.one (pot 0)) (by simp [shield])
    simp only [residual,abs_le] at e
    norm_num [abs_le]
    constructor <;> linarith
  | succ j ih =>
    have e := residual_small h (g:=.add (pot j.castSucc) (pot j.castSucc) (pot j.succ))
      (by simp only [shield,List.mem_append,List.mem_cons,List.mem_ofFn]
          exact .inl (.inr ⟨j,rfl⟩))
    simp only [residual,abs_le] at e
    rw [Fin.val_succ,pow_succ (3:ℝ) (j.val+1)]
    rw [abs_le,Fin.val_castSucc] at ih
    have big := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=j.val+1)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem shield_bound (h : sumSquares (shield vs k) x ≤ 1) (full : ∀ i, i ∈ vs) :
    Bounded x (3^(k+1)+6) := by
  intro j
  rcases j with ⟨i,c⟩|j
  · have e {g : Gate (Extra V k)} (a : g ∈ boxGates i k) : |residual g x| ≤ 1 :=
      residual_small h (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,full i,a⟩))
    have u := e (g:=.mul (old i) (old i) (.inl (i,2))) (by simp [boxGates])
    have v := e (g:=.mul (slack i) (slack i) (.inl (i,3))) (by simp [boxGates])
    have w := e (g:=.add (.inl (i,2)) (.inl (i,3)) (pot (Fin.last k))) (by simp [boxGates])
    have top := shield_radius h (Fin.last k)
    simp only [residual,old,slack,abs_le,Fin.val_last] at u v w top
    have pos : 0 ≤ (3:ℝ)^(k+1) := by positivity
    have a := sq_nonneg (x (.inl (i,0)))
    have b := sq_nonneg (x (.inl (i,1)))
    fin_cases c <;> rw [abs_le] <;> constructor <;> dsimp <;>
      nlinarith only [a,b,top,u,v,w,pos,sq_nonneg (x (.inl (i,0))-1),
        sq_nonneg (x (.inl (i,0))+1),sq_nonneg (x (.inl (i,1))-1),
        sq_nonneg (x (.inl (i,1))+1)]
  · exact (shield_radius h j).trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (show j.val+1 ≤ k+1 by omega)).trans (by linarith))

theorem compact_enclosing (full : ∀ i, i ∈ vs) (G : List (Gate V)) (k : ℕ) :
    ∃ B, ∀ z, sumSquares (enclosing vs G k) z ≤ 1 → Bounded z B := by
  refine ⟨3^(k+1)+6,fun z h => shield_bound (vs:=vs) ?_ full⟩
  rw [enclosing,split_error] at h
  exact (le_add_of_nonneg_left (squares_nonneg _ _)).trans h

theorem shield_exact {z : Extra V k → ℝ} (names : List V) (full : ∀ i, i ∈ names)
    (g : Solves (shield names k) z) : ∀ i, (z (old i))^2 ≤ 2^k := by
  have values (i : Fin (k+1)) : z (pot i) = 2^i.val := by
    induction i using Fin.induction with
    | zero =>
      have a := g (.one (pot 0)) (by simp [shield])
      simpa [Gate.holds] using a
    | succ j ih =>
      have a := g (.add (pot j.castSucc) (pot j.castSucc) (pot j.succ))
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩)))
      rw [Gate.holds,ih] at a
      rw [← a,Fin.val_castSucc,Fin.val_succ,pow_succ]
      ring
  intro i
  have e : Solves (boxGates i k) z := fun l hl =>
    g _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,full i,hl⟩))
  have u := e (.mul (old i) (old i) (.inl (i,2))) (by simp [boxGates])
  have v := e (.mul (slack i) (slack i) (.inl (i,3))) (by simp [boxGates])
  have t := e (.add (.inl (i,2)) (.inl (i,3)) (pot (Fin.last k))) (by simp [boxGates])
  rw [Gate.holds,values,Fin.val_last] at t
  rw [Gate.holds] at u v
  change (z (old i))^2 ≤ 2^k
  nlinarith only [u,v,t,sq_nonneg (z (slack i))]


variable [Fintype V]

def stages (n m k : ℕ) := 17+(15*n+m+4*k)

set_option maxHeartbeats 600000

theorem near_implies_exact {G : List (Gate V)} {w : V → ℝ}
    (bound : ∀ i, (w i)^2 ≤ 2^k)
    (small : sumSquares G w < (1/2:ℝ)^(2^stages (Fintype.card V) G.length k)) :
    ∃ y, Solves G y ∧ ∀ i, (y i)^2 ≤ 2^k := by
  classical
  let names := (Finset.univ : Finset V).toList
  have full (i : V) : i ∈ names := by simp [names]
  have eq : stages (Fintype.card V) G.length k =
      budget (Fintype.card (Extra V k)+2) (enclosing names G k).length := by
    rw [size_enclosing]
    simp only [stages,budget,Extra,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      names,Finset.length_toList,Finset.card_univ]
    omega
  have near : sumSquares (enclosing names G k) (extend w k) <
      threshold (Fintype.card (Extra V k)) (enclosing names G k).length := by
    have th := congrArg (fun n : ℕ => (1/2:ℝ)^(2^n : ℕ)) eq
    exact (exact_error bound names G).trans_lt (small.trans_eq th)
  obtain ⟨z,g⟩ := gap (compact_enclosing full G k) near
  rw [enclosing,join_iff,rename_iff] at g
  exact ⟨_,g.1,shield_exact names full g.2⟩

end VertexDecision.RealSystem.Distance
