import VertexDecision.DiskSeams

noncomputable section
namespace VertexDecision.DiskSection

open Flare DiskArms

structure Ready (M q : ℝ) (u : Fin 3 → V3) (g : V2) : Prop where
  distinct : Function.Injective (fun i => (u i).1)
  area : Separation.orient (u 0) (u 1) (u 2) ≠ 0
  narrow : ∀ i j, 100*M*q*|(u j).2.1-(u i).2.1| ≤ |(u j).1-(u i).1|
  rise : ∀ i j, (u j).2.2-(u i).2.2 = g.1*((u j).1-(u i).1)+g.2*((u j).2.1-(u i).2.1)
  shear : Correction M q g

abbrev Order := Equiv.Perm (Fin 3)

private theorem sorted {x : Fin 3 → ℝ} (h : Function.Injective x) :
    ∃ σ : Order, x (σ 0) < x (σ 1) ∧ x (σ 1) < x (σ 2) := by
  have a := h.ne (show (0 : Fin 3) ≠ 1 by decide)
  have b := h.ne (show (1 : Fin 3) ≠ 2 by decide)
  have c := h.ne (show (0 : Fin 3) ≠ 2 by decide)
  rcases lt_or_gt_of_ne a with x01|x10
  · rcases lt_or_gt_of_ne b with x12|x21
    · exact ⟨Equiv.refl _,x01,x12⟩
    · rcases lt_or_gt_of_ne c with x02|x20
      · exact ⟨Equiv.swap 1 2,x02,x21⟩
      · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 2),x20,x01⟩
  · rcases lt_or_gt_of_ne c with x02|x20
    · exact ⟨Equiv.swap 0 1,x10,x02⟩
    · rcases lt_or_gt_of_ne b with x12|x21
      · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2),x12,x20⟩
      · exact ⟨Equiv.swap 0 2,x21,x10⟩

theorem rim_ordered {x : Fin 3 → ℝ} (h : Function.Injective x) :
    ∃ (σ : Order) (s : ℝ), (s = 1 ∨ s = -1) ∧
      0 < s*(x (σ 2)-x (σ 1)) ∧ s*(x (σ 2)-x (σ 1)) ≤ s*(x (σ 1)-x (σ 0)) := by
  obtain ⟨σ,a,b⟩ := sorted h
  rcases le_total (x (σ 2)-x (σ 1)) (x (σ 1)-x (σ 0)) with g|g
  · exact ⟨σ,1,.inl rfl,by simpa using b,by simpa using g⟩
  · refine ⟨(Equiv.swap 0 2).trans σ,-1,.inr rfl,?_,?_⟩
    · change 0 < -1*(x (σ 0)-x (σ 1))
      linarith only [a]
    · change -1*(x (σ 0)-x (σ 1)) ≤ -1*(x (σ 1)-x (σ 2))
      linarith only [g]

variable {M q ν : ℝ} {u : Fin 3 → V3} {g : V2}

private theorem area_perm (h : Ready M q u g) (σ : Order) :
    Separation.orient (u (σ 0)) (u (σ 1)) (u (σ 2)) ≠ 0 := by
  have a := σ.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have b := σ.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have c := σ.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  generalize σ 0 = i, σ 1 = j, σ 2 = k at *
  have nz := h.area
  unfold Separation.orient at nz ⊢
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact (a rfl).elim
    | exact (b rfl).elim
    | exact (c rfl).elim
    | intro e; apply nz; exact e
    | intro e; apply nz; change _ = 0 at e; norm_num at e; linear_combination e
    | intro e; apply nz; change _ = 0 at e; norm_num at e; linear_combination -e

theorem Ready.chart_at (h : Ready M q u g) (big : 10000 ≤ M) (many : 1 ≤ q)
    (central : |ν| ≤ 1/2) (σ : Order) (s : ℝ) (ss : s = 1 ∨ s = -1)
    (fp : 0 < s*((u (σ 2)).1-(u (σ 1)).1))
    (le : s*((u (σ 2)).1-(u (σ 1)).1) ≤ s*((u (σ 1)).1-(u (σ 0)).1)) :
    let p := u (σ 0)
    let r := u (σ 1)
    let z := u (σ 2)
    let E := s*(r.1-p.1)
    let F := s*(z.1-r.1)
    let m := (z.2.1-p.2.1)/(E+F)
    ∃ c : Chart, c.anchor = u ∘ σ ∧ c.M = M ∧ c.drift = ν ∧ c.Valid q ∧
      c.O = p ∧ c.F = F ∧ c.h = E/F-1 ∧ c.sign = s ∧ c.slope = m ∧
      c.μ = (r.2.1-p.2.1-m*E)/E ∧ c.g = g := by
  let p := u (σ 0)
  let r := u (σ 1)
  let z := u (σ 2)
  let E := s*(r.1-p.1)
  let F := s*(z.1-r.1)
  let R := E/F-1
  let m := (z.2.1-p.2.1)/(E+F)
  let a := (r.2.1-p.2.1-m*E)/E
  change 0 < F at fp
  change F ≤ E at le
  have ep := fp.trans_le le
  have w : 0 < E+F := add_pos ep fp
  have er : s*E = r.1-p.1 := by unfold E; rcases ss with e|e <;> rw [e] <;> ring
  have ef : s*F = z.1-r.1 := by unfold F; rcases ss with e|e <;> rw [e] <;> ring
  have ez : s*(E+F) = z.1-p.1 := by rw [mul_add,er,ef]; ring
  have sz : |s| = 1 := by rcases ss with e|e <;> rw [e] <;> norm_num
  have aF : |z.1-r.1| = F := by rw [← ef,abs_mul,sz,one_mul,abs_of_pos fp]
  have aZ : |z.1-p.1| = E+F := by rw [← ez,abs_mul,sz,one_mul,abs_of_pos w]
  have n : 0 ≤ R := sub_nonneg.mpr ((le_div_iff₀ fp).mpr (by simpa using le))
  have eq : F*(1+R) = E := by
    rw [show 1+R = E/F by unfold R; ring,mul_div_cancel₀ _ fp.ne']
  have mh : m*(E+F) = z.2.1-p.2.1 := div_mul_cancel₀ _ w.ne'
  have ah : a*E = r.2.1-p.2.1-m*E := div_mul_cancel₀ _ ep.ne'
  have an : a ≠ 0 := by
    intro e
    apply area_perm h σ
    change (r.1-p.1)*(z.2.1-p.2.1)-(r.2.1-p.2.1)*(z.1-p.1) = 0
    rw [e,zero_mul] at ah
    rw [← er,← ez,← mh,show r.2.1-p.2.1 = m*E by linarith only [ah]]
    ring
  have base : 100*M*q*|m| ≤ 1 := by
    apply le_of_mul_le_mul_right _ w
    rw [mul_assoc,← abs_of_pos w,← abs_mul,mh,one_mul]
    rw [abs_of_pos w,← aZ]
    exact h.narrow _ _
  have middle : 100*M*q*|a| *(1+R) ≤ 2 := by
    have nz := h.narrow (σ 1) (σ 2)
    change 100*M*q*|z.2.1-r.2.1| ≤ |z.1-r.1| at nz
    rw [aF] at nz
    have eq2 : a*E = m*F-(z.2.1-r.2.1) := by linarith only [mh,ah]
    have up := mul_le_mul_of_nonneg_left (abs_sub (m*F) (z.2.1-r.2.1))
      (show 0 ≤ 100*M*q from mul_nonneg
        (mul_nonneg (by norm_num) (by linarith only [big])) (by linarith only [many]))
    rw [← eq2,abs_mul,abs_of_pos ep,abs_mul,abs_of_pos fp] at up
    apply le_of_mul_le_mul_left _ fp
    rw [show F*(100*M*q*|a| *(1+R)) = 100*M*q*|a| *(F*(1+R)) by ring,eq]
    linarith only [up,nz,mul_le_mul_of_nonneg_right base fp.le]
  let c : Chart := ⟨p,F,R,s,m,a,M,ν,g,fp,n,ss,an,big⟩
  refine ⟨c,?_,rfl,rfl,⟨many,?_,base,middle,h.shear⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have cr : r.2.2-p.2.2 = g.1*(r.1-p.1)+g.2*(r.2.1-p.2.1) := h.rise _ _
    have cz : z.2.2-p.2.2 = g.1*(z.1-p.1)+g.2*(z.2.1-p.2.1) := h.rise _ _
    funext i
    fin_cases i
    · change (p.1+s*0,p.2.1+0,p.2.2+0+g.1*(s*0)+g.2*0) = p
      simp
    · change (p.1+s*(F*(1+R)),p.2.1+(m*(F*(1+R))+a*(F*(1+R))),
        p.2.2+0+g.1*(s*(F*(1+R)))+g.2*(m*(F*(1+R))+a*(F*(1+R)))) = r
      rw [eq,er,show m*E+a*E = r.2.1-p.2.1 by linarith only [ah]]
      apply Prod.ext
      · dsimp; linarith
      apply Prod.ext <;> dsimp <;> linarith only [cr]
    · change (p.1+s*(F*(1+R)+F),p.2.1+m*(F*(1+R)+F),
        p.2.2+0+g.1*(s*(F*(1+R)+F))+g.2*(m*(F*(1+R)+F))) = z
      rw [eq,ez,mh]
      apply Prod.ext
      · dsimp; linarith
      apply Prod.ext <;> dsimp <;> linarith only [cz]
  · change |ν| ≤ 3/4
    linarith only [central]

theorem Ready.chart (h : Ready M q u g) (big : 10000 ≤ M) (many : 1 ≤ q) (central : |ν| ≤ 1/2) :
    ∃ (σ : Order) (c : Chart), c.anchor = u ∘ σ ∧ c.M = M ∧ c.drift = ν ∧ c.Valid q := by
  obtain ⟨σ,s,ss,fp,le⟩ := rim_ordered h.distinct
  obtain ⟨c,p,v,t,k,_⟩ := h.chart_at big many central σ s ss fp le
  exact ⟨σ,c,p,v,t,k⟩

end VertexDecision.DiskSection
