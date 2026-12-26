import VertexDecision.UniversalOpenSecond

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology
open Narrow (signX)

variable {r L : ℝ} {m i k : ℕ} {j : Bool} {a : ℕ → Turn} {f : ℝ → ℕ → Turn}

structure Clear (m : ℕ) (L : ℝ) (j : Bool) (a : ℕ → Turn) : Prop where
  hinge : ∀ i, i ≤ m+2 → flat m L j a i ∩ flat m L j a (i+1) = {draw m L j a (i+1) 0}
  apart : ∀ i l, i+2 ≤ l → l ≤ m+3 → Disjoint (flat m L j a i) (flat m L j a l)

theorem SmallPath.clear (p : SmallPath f) (big : 40000 ≤ L) (j : Bool)
    (series : ∀ᶠ t : ℝ in 𝓝[>] 0, StrictSeries (f t) m (World.key L j)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Clear m L j (f t) := by
  have u : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : Fin (m+3),
      flat m L j (f t) i ∩ flat m L j (f t) (i+1) = {draw m L j (f t) (i+1) 0} :=
    eventually_all.mpr fun i => p.adjacent big j (by omega)
  have v : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i l : Fin (m+4), i.val+2 ≤ l.val →
      Disjoint (flat m L j (f t) i) (flat m L j (f t) l) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    by_cases e : i.val+2 ≤ l.val
    · by_cases c : i.val+2 = l.val
      · filter_upwards [p.second big j (i:=i.val) (by omega) series] with t h _
        rwa [← c]
      filter_upwards [p.far big j (i:=i.val) (m:=m) (k:=l.val-i.val) (by omega) (by omega)] with t h _
      rwa [Nat.add_sub_cancel' (by omega)] at h
    exact Eventually.of_forall fun _ g => (e g).elim
  filter_upwards [u,v] with t h g
  exact ⟨fun i hi => h ⟨i,by omega⟩,fun i l k e => g ⟨i,by omega⟩ ⟨l,by omega⟩ k⟩

structure Ready (m : ℕ) (L ε : ℝ) (a : ℕ → Turn) : Prop where
  small : ∀ i, Narrow.Small (a i) ∧ 0 < (a i).s ∧ (a i).s < ε
  series : ∀ j, StrictSeries a m (World.key L j)
  turns : ∃ δ : ℝ, 0 < δ ∧ ∀ b, Retreat.near δ b → acceptsTurn L (a (m+2)) b

theorem ready (m : ℕ) (big : 40000 ≤ L) {ε : ℝ} (e : 0 < ε) :
    ∃ a, Ready m L ε a := by
  obtain ⟨a,δ,d,u,w,z,h⟩ := opening m big e
  refine ⟨a,u,?_,δ,d,fun b hb => h b hb.1 hb.2⟩
  intro j
  cases j
  · exact w
  exact z

theorem ready_path (m : ℕ) (big : 40000 ≤ L) :
    ∃ f, SmallPath f ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, Ready m L t (f t) := by
  let tol (t : ℝ) := if 0 < t then t else 1
  choose f h using fun t : ℝ => ready m big (show 0 < tol t by
    unfold tol; split <;> first | assumption | norm_num)
  have r : ∀ᶠ t : ℝ in 𝓝[>] 0, Ready m L t (f t) := by
    filter_upwards [self_mem_nhdsWithin] with t p
    simpa only [tol,ite_eq_left (show 0 < t from p)] using h t
  have id0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨f,⟨?_,?_,fun i => Eventually.of_forall fun t => ((h t).small i).2.1⟩,r⟩
  · intro i
    have v : Tendsto (fun t : ℝ => 1-t) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub id0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' v tendsto_const_nhds ?_
      (Eventually.of_forall fun t => WeakPrecision.cos_le _)
    filter_upwards [r] with t g
    obtain ⟨b,z,q⟩ := g.small i
    nlinarith only [(Narrow.loss b).2,b.2.2,z,q]
  intro i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds id0
    (Eventually.of_forall fun t => ((h t).small i).2.1.le) (r.mono fun _ g => (g.small i).2.2.le)

theorem clear_rows (m : ℕ) (big : 40000 ≤ L) {ε : ℝ} (e : 0 < ε) :
    ∃ a, Ready m L ε a ∧ ∀ j, Clear m L j a := by
  obtain ⟨f,p,h⟩ := ready_path m big
  have g : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, Clear m L j (f t) :=
    eventually_all.mpr fun j => p.clear big _ (h.mono fun _ q => q.series j)
  obtain ⟨t,r,d,k⟩ := (h.and (g.and ((gt_mem_nhds e).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨f t,⟨fun i => ⟨(r.small i).1,(r.small i).2.1,lt_trans (r.small i).2.2 k⟩,
    r.series,r.turns⟩,d⟩

end VertexDecision.Ten.Opening
