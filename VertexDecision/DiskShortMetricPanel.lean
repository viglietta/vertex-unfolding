import VertexDecision.DiskShortMetricTip
import VertexDecision.DiskStrictPath

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare DiskStrict Branches DiskArms

variable {c : Profile} {t q : ℝ} {W : V3}

def Close (c : Profile) (t : ℝ) := ∀ i j, Nearby t (c.foot i) (c.anchor j)

theorem close_of_batch {D F : Type} {b : Batch D} {M B : ℝ} {walls : F → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ} (valid : b.Valid M q walls rim rank)
    (frame : Frames walls rim) (bp : 0 < B)
    (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ B^2)
    (d : D) (far : 2*M*B ≤ b.t d) (g : Fin 3) : Close ⟨b.chart d,g⟩ (b.t d) := by
  intro i j
  change Nearby (b.t d) ((b.chart d).foot (keep g i)) ((b.chart d).anchor j)
  rw [(valid.ready d).exact,Function.comp_apply]
  exact valid.broad frame bp small far _ _

theorem Close.nearby (h : c.Close t) (i j : Index) : Nearby t (c.foot i) (c.foot j) := by
  rw [c.foot_eq j]
  exact h i _

theorem Close.ray (h : c.Close t) (ok : c.C.Valid q) (i : Index) :
    Ray c.C.M t c.C.O (c.point t i) := by
  have e : c.anchor 0 = c.C.O := by simp [anchor,Chart.anchor,Chart.world]
  have f := h i 0
  rw [e] at f
  exact ⟨_,_,f,ok.speed _,rfl⟩

theorem Close.panel (h : c.Close t) (ok : c.C.Valid q) (tp : 0 < t)
    (i : Index) (right : Bool) (p : V2) :
    ∃ f : V3 → V2, Panel (c.foot i) (c.foot (next i)) (c.point t i)
      (c.point t (next i)) t f ∧ f (if right then c.point t (next i) else c.point t i) = p := by
  have test (u : Index) : dot3 (c.point t i-c.foot u) (c.point t (next i)-c.foot u) < 0 := by
    have s := theta_range c.C.big
    have l : 0 < DiskArms.scale t := by unfold DiskArms.scale; positivity
    rcases c.near ok i (c.foot u) (h.nearby i u) (h.nearby (next i) u) with ⟨a,b⟩|⟨a,b⟩
    · exact wide_rim (arms a b c.C.big tp) s.1 s.2 l
    · rw [show ∀ a b, dot3 a b = dot3 b a from fun a b => by simp [dot3,mul_comm]]
      exact wide_rim (arms a b c.C.big tp) s.1 s.2 l
  let k := c.gap i/(c.gap i+t)
  have eq : c.foot (next i)-c.foot i = k • (c.point t (next i)-c.point t i) := by
    have z := add_pos_of_nonneg_of_pos (c.gap_nonnegative i) tp
    unfold k
    rw [c.foot_gap,c.point_gap,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ z.ne']
  have ne (j : Index) : c.foot (next i) ≠ c.point t j := by
    intro e
    have y := congrArg c.level.atPt e
    rw [c.level_foot,c.level_point] at y
    exact tp.ne y
  obtain ⟨_,_,flat⟩ := c.flat ok tp i (c.foot i) (h.nearby i i) (h.nearby (next i) i)
  exact place_panel flat (ne _) (ne _) k eq (fun _ x => x.elim (fun e => e.symm ▸ test i)
    (fun e => e.symm ▸ test (next i))) right p

theorem Close.pair (h : c.Close t) (ok : c.C.Valid q) (tp : 0 < t)
    (tall : Tall c.C.O W (1000*c.C.M*t)) (i : Index) (p : V2) :
    ∃ (z : ℝ) (u v : V2), 500*c.C.M*t < z ∧ sq3 (W-c.point t (next i)) = 2*z^2 ∧
      DiskStrict.Join (c.point t i) (c.point t (next i)) (c.point t (next (next i))) W p
        (diagonal p z) (diagonal p (2*z)) u v := by
  obtain ⟨_,_,x⟩ := c.flat ok tp i (c.anchor 0) (h i 0) (h (next i) 0)
  obtain ⟨_,_,y⟩ := c.flat ok tp (next i) (c.anchor 0) (h (next i) 0) (h (next (next i)) 0)
  exact tall_join x.long y.long (h.ray ok _) (h.ray ok _) c.C.big tp tall p

end VertexDecision.DiskSection.ShortBand.Profile
