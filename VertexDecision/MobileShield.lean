import VertexDecision.FixedShield

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


variable {u v p q : Main Q} {w r f g : Pole} {c d : Bool}

theorem link_size {h : ℝ} (lo : 0 < h) (hi : h ≤ 1/10^16)
    {x : V2} (hx : x ∈ outline (Lock.Plate.link h)) : sq2 x ≤ 2 := by
  simp only [outline,Lock.Plate.corners,Set.mem_ofPred_eq,Lock.Plate.link,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [sq2,dot2,Lock.Plate.next,Lock.Plate.lower,Lock.Plate.upper,E,perp] <;> nlinarith

theorem short_link {o b x : V2} {f : V2 → V2} (tiny : Tiny s)
    (h : marked s ((Lock.delta s)^2) o b f)
    (p : Near (1/100) o) (hx : x ∈ f '' outline (Lock.Plate.link ((Lock.delta s)^2))) :
    Near 1 ((0,s^2)+x) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨lo,hi,_⟩ := rounding tiny.1 tiny.sm
  have e := h.2.2 u hu 0 (by simp [outline,Lock.Plate.corners])
  rw [h.1,sub_zero] at e
  have low := link_size lo hi hu
  have high : sq2 (f u-o) ≤ 1/4 := by
    rw [e]
    have l := mul_le_mul_of_nonneg_left low (show 0 ≤ 2*s^4 by positivity)
    linarith [(Scale.fourth tiny.1 tiny.sm).tiny]
  have a := sq_nonneg ((f u).1-o.1)
  have k := sq_nonneg ((f u).2-o.2)
  have r : s^2 ≤ 1/100 := by linarith [(Scale.fourth tiny.1 tiny.sm).drift]
  simp only [sq2,dot2,Near,abs_le,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at high p ⊢
  have i : |(f u).1-o.1| ≤ 1/2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    rw [sq_abs]; nlinarith
  have j : |(f u).2-o.2| ≤ 1/2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    rw [sq_abs]; nlinarith
  rw [abs_le] at i j
  exact ⟨⟨by linarith,by linarith⟩,by linarith [sq_nonneg s],by linarith⟩

namespace Design
variable (D : Design Q s)

theorem stop_link (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (l : Bool)
    (h : D.Intrusion u (hPlate use e l 8) w c z 3 .hinge) : False := by
  have k : ∀ x ∈ D.region (hPlate use e l 8), Near 1 (x - D.atPin z 3) := by
    have g : Near (1/100) (D.gap z) := by
      have a := D.close use
      simp only [gap,Near,abs_le] at a ⊢
      exact ⟨⟨by linarith,by linarith⟩,by linarith [D.scale.drift],by linarith [sq_nonneg s]⟩
    have a : marked s ((Lock.delta s)^2) (D.adjacent z l) (D.bend z)
        (path (D.adjacent z l) (D.bend z)) := by
      cases l
      · exact (D.bending use e).1.lower
      · exact (D.bending use e).1.upper
    have l' : Near (1/100) (D.adjacent z l) := by
      cases l
      · exact g
      · norm_num [adjacent,Near]
    rintro _ ⟨x,hx,rfl⟩
    change Near 1 (D.atPin z 3 + (0,s^2) + path (D.adjacent z l) (D.bend z) x - D.atPin z 3)
    rw [add_assoc,add_sub_cancel_left]
    exact short_link D.tiny a l' ⟨x,hx,rfl⟩
  exact mask_link h.mask (cage h.bad h.beam k)

theorem stop_bar (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b)) (l : Bool)
    (h : D.Intrusion u (bFace use e (.inl l)) w c z 0 .bar) : False := by
  have k : ∀ v ∈ D.region (bFace use e (.inl l)),
      |v.1-(D.atPin z 0).1| ≤ 1 ∧ |v.2-(D.atPin z 0).2| ≤ 53 := by
    have small : |(D.postBar z).1| ≤ 1/10000000 := by
      obtain ⟨_,i,j,rfl,_⟩ := bar_key e
      change |(D.diff (.diagonal i j)).1| ≤ _
      rw [D.diag use.1 use.2]
      exact (D.sx use.1).trans (by linarith [D.scale.drift])
    have high : 99 ≤ (D.postBar z).2 ∧ (D.postBar z).2 ≤ 101 := by
      have y := abs_le.mp (D.close use).2
      simp only [postBar,hub]
      constructor <;> linarith
    obtain ⟨hp,hs,tp,ts⟩ := rounding D.tiny.1 D.tiny.sm
    rw [D.region_bar,bars,Port.unionBar,D.start]
    rintro _ ⟨x,hx,rfl⟩
    simp only [Prod.fst_add,Prod.snd_add,abs_le]
    cases l
    · have a := hat_limits (d:=D.postBar z) tp ts hx
      simp only [ratio,ite_true,abs_le] at small a
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    · have a := plank_limits hp hs small high.1 high.2 hx
      have x := abs_le.mp (a.width high.2)
      have y := a.height
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  obtain ⟨x,y⟩ := cage h.bad h.beam k
  exact mask_long h.mask x y

theorem core_clear (ok : Usable Q s u w c) (p : Main Q) :
    Apart (D.screen u w c) (D.region p) := by
  obtain ⟨v,r,h⟩ := next_to ok.active
  induction p using main_cases with
  | grid g =>
    apply D.ordinary_clear h ok (by trivial)
    rw [D.region_pad]
    exact pad_within D.scale D.board (padAt g) _ (home_used (Q:=Q) (.inl g))
  | wire p i =>
    exact D.ordinary_clear h ok rfl (D.within (a:=p.kind.inward (Wire.pos i))
      (b:=.plain) (c:=.single) (d:=.plain) rfl rfl)
  | @pair z a t use e l =>
    by_contra bad
    exact D.stop_panel use e l (D.local_intrusion (d:=.check t) (z:=z) (a:=a) ⟨use,e,l,rfl⟩ ok bad)
  | @hinge z use e j =>
    by_contra bad
    have f := D.local_intrusion (d:=.hinge) (z:=z) (a:=3) ⟨rfl,use,e,j,rfl⟩ ok bad
    rcases j with (l|l)|i|i
    · exact D.stop_tip use e (!l) f
    · exact D.stop_link use e l f
    all_goals
      apply bad
      apply D.ordinary_clear h ok (by fin_cases i <;> rfl)
      apply D.within (a:=southArm i) (b:=eastArm i) (c:=northArm i) (d:=westArm i) (by fin_cases i <;> rfl)
      fin_cases i <;> rfl
  | @bar z b use e j =>
    by_contra bad
    have f := D.local_intrusion (d:=.bar b) (z:=z) (a:=0) ⟨rfl,use,e,j,rfl⟩ ok bad
    rcases j with l|(l|i)|(l|i)
    · exact D.stop_bar use e l f
    · exact D.stop_jaw use e true l f
    · apply bad
      apply D.ordinary_clear h ok (by exact bank_fixed true (.inr i))
      exact D.within (by exact bank_fixed true (.inr i)) (bank_profile _ _ _ true (.inr i))
    · exact D.stop_jaw use e false l f
    · apply bad
      apply D.ordinary_clear h ok (by exact bank_fixed false (.inr i))
      exact D.within (by exact bank_fixed false (.inr i)) (bank_profile _ _ _ false (.inr i))

end Design
end VertexDecision.Trace.Build
