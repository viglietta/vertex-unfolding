import VertexDecision.Design

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}

namespace Design

variable (D : Design Q s)

def Pass (z : Slot) (a : Fin 8) (t : Test) :=
  0 ≤ dot2 (V z a - t.skew • U z a) (D.diff z - t.rise (s^4) • V z a)

theorem pass_pair (ha : a.val ≤ 1) (t : Test) (zero : t.rise (s^4) = 0)
    (gap : dot2 (V z 0 - t.skew • U z 0) (D.diff z) = 0) :
    D.Pass z a t := by
  have p : a = 0 ∨ a = 1 := by omega
  unfold Pass
  rw [zero,zero_smul,sub_zero]
  rcases p with rfl|rfl
  · exact gap.ge
  obtain ⟨i,j,k,l,_⟩ := axes_at z
  rw [← i] at k
  rw [← j] at l
  rw [k,l]
  simp [dot2] at gap ⊢
  linarith

theorem pass_flat (h : z.swap = true) (ha : a.val ≤ 1) (dx : (D.diff z).1 = 0) :
    D.Pass z a .zero := by
  have v : V z 0 = E := by rw [(axes_at z).2.1]; simp [transverse,h,Slide.E,E]
  have u : U z 0 = -N := by rw [(axes_at z).1]; simp [tangentFrame,tangent,transverse,h,Slide.E,Slide.N,N]
  apply D.pass_pair ha _ rfl
  simp [v,Test.skew,dot2,E,dx]

theorem pass_diag (h : z.swap = false) (ha : a.val ≤ 1) (g : proj (D.diff z) = 0) :
    D.Pass z a .slant := by
  have v : V z 0 = N := by rw [(axes_at z).2.1]; simp [transverse,h,Slide.N,N]
  have u : U z 0 = E := by rw [(axes_at z).1]; simp [tangentFrame,tangent,transverse,h,Slide.E,Slide.N,E]
  apply D.pass_pair ha _ rfl
  simp [u,v,Test.skew,dot2,E,N,proj] at g ⊢
  linarith

theorem pass_pins (h : z.used (n+3*m)) (q : code Q z 3 = some .hinge) (ha : a.val < 3) :
    D.Pass z a .zero := by
  have x := (D.pinBay h q).2
  obtain ⟨_,u,_,v,_,w⟩ := axes_at z
  have k : a=0 ∨ a=1 ∨ a=2 := by omega
  simp only [Pass,Test.rise,Test.skew,zero_smul,sub_zero]
  rcases k with rfl|rfl|rfl
  · exact (u.symm ▸ x : dot2 (V z 0) (D.diff z) = 0).ge
  · rw [v]; simp [dot2] at x ⊢; linarith
  · exact (w.symm ▸ x : dot2 (V z 2) (D.diff z) = 0).ge

theorem requested {t : VertexDecision.Array.Task}
    (c : VertexDecision.Array.Task.choose Q z = some t) : t.test D.pts (s^4) :=
  (schedule_iff Q _ _).mpr D.layout.2.2.2 _ (VertexDecision.Array.Task.source c).1

theorem across_low (h : i < n)
    (e : code Q (.across i 0) a = some (.check t)) (k : 4 ≤ a.val) :
    D.Pass (.across i 0) a t := by
  have tests := D.layout.2.1 ⟨i,h⟩
  have x : s^4/2 ≤ xx D.pts i ∧ xx D.pts i ≤ 2*s^4 := ⟨tests.1,tests.2.1⟩
  have u : i < n+3*m := by omega
  unfold Pass
  rw [D.across u (Nat.zero_le _)]
  by_cases c : VertexDecision.Array.Task.choose Q (.across i 0) = some (.unit i)
  · have q : xx D.pts i = s^4 := D.requested c
    fin_cases a <;> simp [code,h,c,testPin] at e k <;> subst t <;>
      norm_num [V,firstPort,Port.outward,Port.direction,choice,designs,Slot.swap,
        Pole.unit,dot2,E,Test.skew,Test.rise] <;> linarith
  · fin_cases a <;> simp [code,h,c,testPin] at e k <;> subst t <;>
      norm_num [V,firstPort,Port.outward,Port.direction,choice,designs,Slot.swap,
        Pole.unit,dot2,E,Test.skew,Test.rise] <;> linarith

theorem sum_proj (h : VertexDecision.Array.Task.choose Q (.upper i j) = some (.sum i j)) :
    proj (D.diff (.upper i j)) = 0 := by
  obtain ⟨w,a,_,b,c⟩ := (D.requested h : VertexDecision.Array.across D.pts i j)
  simp only [diff,Slot.left,Slot.right,pos_main,pos_aux,proj,VertexDecision.Array.extra,
    Prod.fst_sub,Prod.snd_sub] at a b c ⊢
  linarith

set_option maxHeartbeats 1000000 in
theorem pass (use : z.used (n+3*m)) (e : code Q z a = some (.check t)) : D.Pass z a t := by
  cases z with
  | across i j =>
    by_cases u : a.val < 4
    · simp only [code,u,ite_true,testPin] at e
      split_ifs at e <;> simp at e
      subst t
      exact D.pass_pins use rfl (by assumption)
    · by_cases v : i < n ∧ j=0
      · obtain ⟨h,rfl⟩ := v
        exact D.across_low h e (by omega)
      · simp [code,u,v] at e
  | rise i j =>
    simp only [code,testPin] at e
    split_ifs at e <;> simp at e
    subst t
    exact D.pass_pins use rfl (by assumption)
  | link i j =>
    simp only [code,pair] at e
    split at e <;> simp at e
    subst t
    exact D.pass_flat rfl (by assumption) (by rw [D.link use.1 use.2])
  | lower i j =>
    simp only [code,pair] at e
    split at e <;> simp at e
    subst t
    apply D.pass_diag rfl (by assumption)
    rw [D.lower use.1 use.2]
    simp [proj]
  | upper i j =>
    simp only [code,pair] at e
    split_ifs at e <;> simp at e
    subst t
    exact D.pass_diag rfl (by assumption) (D.sum_proj (by assumption))
  | diagonal i j =>
    have g : a.val ≤ 1 ∧ t = .slant ∧ VertexDecision.Array.diag D.pts i j := by
      simp only [code,pair] at e
      split at e
      · rename_i u
        split at e <;> simp at e
        obtain ⟨h,rfl⟩ := u
        exact ⟨by assumption,e.symm,(D.layout.2.1 ⟨i,h⟩).2.2⟩
      split at e
      · split at e <;> simp at e
      · rename_i x y c
        split at e <;> simp at e
        have p := (VertexDecision.Array.Task.source c).2
        simp only [VertexDecision.Array.Task.slot,Slot.diagonal.injEq] at p
        obtain ⟨rfl,rfl⟩ := p
        exact ⟨by assumption,e.symm,D.requested c⟩
      · contradiction
    obtain ⟨u,rfl,b⟩ := g
    apply D.pass_diag rfl u
    simp only [diff,Slot.left,Slot.right,pos_main,VertexDecision.Array.diag,proj,
      Prod.fst_sub,Prod.snd_sub] at b ⊢
    linarith

end Design
end VertexDecision.Trace.Build
