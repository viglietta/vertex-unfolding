import VertexDecision.DiskExtract

noncomputable section
namespace VertexDecision.Branches
open Flare

variable {P Q A C : V3} {a c : V2} {L ε : ℝ}

private theorem fourth (h : FlatPanel P A C L ε a c) (k : ℝ)
    (eq : Q-P = k • (C-A)) :
    sq2 (k • (c-a)) = sq3 (Q-P) ∧
    sq2 (k • (c-a)-a) = sq3 (Q-A) ∧ sq2 (k • (c-a)-c) = sq3 (Q-C) := by
  have u := h.left
  have v := h.right
  have w := h.base
  have e : Q = P+k • (C-A) := by rw [← eq]; abel
  subst Q
  simp only [sq2,sq3,dot2,dot3,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at u v w ⊢
  refine ⟨?_,?_,?_⟩
  · linear_combination k^2*w
  · linear_combination (1+k)*u-k*v+(k^2+k)*w
  · linear_combination k*u+(1-k)*v+(k^2-k)*w

set_option maxHeartbeats 550000 in
theorem FlatPanel.trapezoid (h : FlatPanel P A C L ε a c)
    (qa : Q ≠ A) (qc : Q ≠ C) (k : ℝ) (eq : Q-P = k • (C-A)) :
    ∃ g : V3 → V2, g P = 0 ∧ g Q = k • (c-a) ∧ g A = a ∧ g C = c ∧
      ∀ x y, (x = P ∨ x = Q ∨ x = A ∨ x = C) → (y = P ∨ y = Q ∨ y = A ∨ y = C) →
        sq2 (g x-g y) = sq3 (x-y) := by
  obtain ⟨m,mp,ma,mc,_⟩ := h.map
  obtain ⟨qp,qa',qc'⟩ := fourth h k eq
  let g (x : V3) := if x = Q then k • (c-a) else m x
  have gp : g P = 0 := by
    by_cases e : P = Q
    · rw [e]
      simp only [g,ite_true]
      rw [e,sub_self] at qp
      generalize k • (c-a) = u at qp ⊢
      simp only [sq2,sq3,dot2,dot3,Prod.fst_zero,Prod.snd_zero] at qp
      apply Prod.ext
      · change u.1 = 0
        nlinarith only [qp,sq_nonneg u.2]
      · change u.2 = 0
        nlinarith only [qp,sq_nonneg u.1]
    · simp [g,e,mp]
  have gq : g Q = k • (c-a) := by simp [g]
  have ga : g A = a := by simp [g,Ne.symm qa,ma]
  have gc : g C = c := by simp [g,Ne.symm qc,mc]
  have sym (x y : V3) (e : sq2 (g x-g y) = sq3 (x-y)) : sq2 (g y-g x) = sq3 (y-x) := by
    simp only [sq2,dot2,sq3,dot3,Prod.fst_sub,Prod.snd_sub] at e ⊢
    linarith only [e]
  have id (x : V3) : sq2 (g x-g x) = sq3 (x-x) := by simp [sq2,sq3,dot2,dot3]
  have ap : sq2 (g A-g P) = sq3 (A-P) := by rw [ga,gp,sub_zero,h.left]
  have cp : sq2 (g C-g P) = sq3 (C-P) := by rw [gc,gp,sub_zero,h.right]
  have ca : sq2 (g C-g A) = sq3 (C-A) := by rw [gc,ga,h.base]
  have qP : sq2 (g Q-g P) = sq3 (Q-P) := by rw [gq,gp,sub_zero,qp]
  have qA : sq2 (g Q-g A) = sq3 (Q-A) := by rw [gq,ga,qa']
  have qC : sq2 (g Q-g C) = sq3 (Q-C) := by rw [gq,gc,qc']
  refine ⟨g,gp,gq,ga,gc,?_⟩
  rintro x y (rfl|rfl|rfl|rfl) (rfl|rfl|rfl|rfl)
  · exact id _
  · exact sym _ _ qP
  · exact sym _ _ ap
  · exact sym _ _ cp
  · exact qP
  · exact id _
  · exact qA
  · exact qC
  · exact ap
  · exact sym _ _ qA
  · exact id _
  · exact sym _ _ ca
  · exact cp
  · exact sym _ _ qC
  · exact ca
  · exact id _

end VertexDecision.Branches

namespace VertexDecision.DiskSection.Chart
open Flare Branches DiskArms
variable {c : Chart} {q t : ℝ}

theorem spare (tp : 0 < t) (i : Index)
    (flat : ∃ x y, FlatPanel (c.foot i) (c.point t i) (c.point t (next i))
      (scale t) (tilt c.M) x y) :
    ∃ s : Spare, s.shape = c.lateral t i ∧ s.A = c.point t i ∧ s.C = c.point t (next i) := by
  let k := c.gap i/(c.gap i+t)
  have eq : c.foot (next i)-c.foot i = k • (c.point t (next i)-c.point t i) := by
    have z := add_pos_of_nonneg_of_pos (c.gap_nonnegative i) tp
    unfold k
    rw [c.foot_gap,c.point_gap,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ z.ne']
  have ne (j : Index) : c.foot (next i) ≠ c.point t j := by
    intro e
    have p := congrArg c.level.atPt e
    rw [c.level_foot,c.level_point] at p
    exact tp.ne p
  obtain ⟨a,b,h⟩ := flat
  obtain ⟨g,gp,gq,ga,gb,rigid⟩ := h.trapezoid (ne _) (ne _) k eq
  have fin : FiniteFace (c.lateral t i) :=
    ((Set.finite_singleton (c.point t (next i))).insert (c.point t i) |>.insert
      (c.foot (next i))).insert (c.foot i)
  have support : ∀ x, c.lateral t i x →
      front (g (c.point t i)) (g (c.point t (next i))) (g x) ≤ 0 := by
    rw [ga,gb]
    have base : 0 ≤ a.1*(b.2-a.2) := mul_nonneg h.pos.le (sub_nonneg.mpr h.upper.le)
    rintro _ (rfl|rfl|rfl|rfl) <;>
      simp [front,Plane.det,gp,gq,ga,gb,h.vertical] <;> linarith only [base]
  exact ⟨⟨c.lateral t i,fin,c.point t i,c.point t (next i),.inr (.inr (.inl rfl)),
    .inr (.inr (.inr rfl)),h.long,g,rigid,support⟩,rfl,rfl,rfl⟩

end VertexDecision.DiskSection.Chart
