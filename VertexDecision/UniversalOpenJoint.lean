import VertexDecision.UniversalOpenGaps

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology
open Narrow (signX)

variable {r L : ℝ} {m i k : ℕ} {j : Bool} {a : ℕ → Turn} {f : ℝ → ℕ → Turn}

variable {δ : ℝ} {T : Bool → Set V2} {t : Bool → Turn}

structure Strict (m : ℕ) (L : ℝ) (a : ℕ → Turn) (T : Bool → Set V2) (t : Bool → Turn) : Prop where
  rigid : ∀ d j i, ∀ x y, sq2 (layout m L a d j i x - layout m L a d j i y) = sq2 (x-y)
  pattern : ∀ j, World.Layout (fun i => convexHull ℝ (raw m L j i)) m L j
  shape : ∀ d j i, panel m L a d j i = convexHull ℝ (layout m L a d j i '' raw m L j i)
  common : ∀ d j, panel m L a d j (m+3) = hub L
  anchors : ∀ d j i, i ≤ m+2 →
    layout m L a d j i (anchor (World.key L j) m i) = layout m L a d j (i+1) 0
  hinge : ∀ d j i, i ≤ m+2 →
    panel m L a d j i ∩ panel m L a d j (i+1) = {layout m L a d j (i+1) 0}
  apart : ∀ d j i k, i+2 ≤ k → k ≤ m+3 → Disjoint (panel m L a d j i) (panel m L a d j k)
  cross : ∀ d j d' j' i k, i ≤ m+2 → k ≤ m+2 → (d ≠ d' ∨ j ≠ j') →
    Disjoint (panel m L a d j i) (panel m L a d' j' k)
  pin : ∀ d, hub L ∩ dock L d (t d) (T d) = {side L d 0}
  remote : ∀ d j i e, i ≤ m+2 → Disjoint (panel m L a d j i) (dock L e (t e) (T e))
  docks : Disjoint (dock L false (t false) (T false)) (dock L true (t true) (T true))

theorem Allowed.strict (u : Allowed m L a δ) (h : ∀ d, Roof L (T d)) (q : ∀ d, Retreat.near δ (t d)) :
    Strict m L a T t := by
  have v := u.toDecorated
  exact ⟨layout_rigid m L a,local_pattern u.big m,panel_eq m L a,panel_hub m L a,
    fun d _ _ e => layout_pin d e,fun d j _ e => v.local_pin d j e,
    fun d j _ _ b e => v.local_gap d j b e,fun _ _ _ _ _ _ b e n => v.other_row b e n,
    fun d => u.pin d (h d) (q d),fun d j _ e b => u.remote (h e) (q e) d e j b,
    u.docks (h false) (h true) (q false) (q true) (by decide)⟩

theorem four_rows (m : ℕ) (big : 40000 ≤ L) {ε : ℝ} (e : 0 < ε) :
    ∃ a δ, Ready m L ε a ∧ Allowed m L a δ ∧ 0 < δ ∧
      ∀ (T : Bool → Set V2) (t : Bool → Turn), (∀ d, Roof L (T d)) →
        (∀ d, Retreat.near δ (t d)) → Strict m L a T t := by
  obtain ⟨a,h,w⟩ := decorate m big e
  obtain ⟨δ,d⟩ := w.arc.exists
  exact ⟨a,δ,h,d,d.pos,fun _ _ => d.strict⟩

theorem free_joint (m : ℕ) (big : 40000 ≤ L) {ε : ℝ} (e : 0 < ε) :
    ∃ a δ, Ready m L ε a ∧ Allowed m L a δ ∧ 0 < δ ∧
      ∀ t : Turn, Retreat.near δ t → Retreat.near ε t ∧ acceptsTurn L (a (m+2)) t := by
  obtain ⟨a,h,w⟩ := decorate m big e
  obtain ⟨v,b,c⟩ := h.turns
  obtain ⟨δ,d,p,q⟩ := (w.arc.and (((gt_mem_nhds b).filter_mono nhdsWithin_le_nhds).and
    ((gt_mem_nhds e).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨a,δ,h,d,d.pos,fun t u => ⟨⟨u.1,u.2.trans q⟩,c t ⟨u.1,u.2.trans p⟩⟩⟩

theorem translate {u v : V2} (span : Plane.det u v ≠ 0) (m : ℕ)
    (big : 40000 ≤ L) {ε : ℝ} (e : 0 < ε) :
    ∃ a δ, Ready m L ε a ∧ Allowed m L a δ ∧
      ∀ᶠ w in 𝓝 (0:V2), ∃ b c d,
        (∀ k ∈ [b,c,d], Retreat.near ε k ∧ acceptsTurn L (a (m+2)) k ∧ Retreat.near δ k) ∧
        (∀ x, Retreat.moved b c d u v x = u+v+x+w) ∧
        ∀ (T : Bool → Set V2) (t : Bool → Turn), (∀ z, Roof L (T z)) →
          (∀ z, t z ∈ [b,c,d,straight]) → Strict m L a T t := by
  obtain ⟨a,δ,h,q,p,r⟩ := free_joint m big e
  refine ⟨a,δ,h,q,?_⟩
  filter_upwards [Retreat.translate span p] with w g
  obtain ⟨b,c,d,u',v',z',y⟩ := g
  have near : ∀ k ∈ [b,c,d], Retreat.near δ k := by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> assumption
  refine ⟨b,c,d,fun k hk => ⟨(r k (near k hk)).1,(r k (near k hk)).2,near k hk⟩,y,?_⟩
  intro T t l j
  apply q.strict l
  intro m'
  have g := j m'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with o|o|o|o <;> rw [o]
  · exact u'
  · exact v'
  · exact z'
  exact ⟨by norm_num [straight],by simpa [straight] using p⟩

end VertexDecision.Ten.Opening
