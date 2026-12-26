import VertexDecision.Retreat

noncomputable section
namespace VertexDecision.Ten
open Flare Branches Retreat Filter Topology

def acceptsTurn (L : ℝ) (a t : Turn) : Prop :=
  level (2*L) (17/20/L) (-9/20) (-9/20) (Connector.long L) a t.c t.s < 0 ∧
  level L (11/20/L) 0 0 (Connector.short L) a t.c (-t.s) < 0

theorem three_joints {u v : V2} (span : Plane.det u v ≠ 0) (m : ℕ)
    {L ε : ℝ} (big : 40000 ≤ L) (pos : 0 < ε) :
    ∃ a : ℕ → Turn, (∀ i, Narrow.Small (a i) ∧ 0 < (a i).s ∧ (a i).s < ε) ∧
      StrictSeries a m (Connector.long L) ∧ StrictSeries a m (Connector.short L) ∧
      ∀ᶠ t in 𝓝 (0:V2), ∃ b c d,
        (∀ k ∈ [b,c,d], near ε k ∧ acceptsTurn L (a (m+2)) k) ∧
        ∀ x, moved b c d u v x = u+v+x+t := by
  obtain ⟨a,δ,p,h,r,q,f⟩ := opening m big pos
  refine ⟨a,h,r,q,?_⟩
  have ok (k : Turn) (small : near (min ε δ) k) : near ε k ∧ acceptsTurn L (a (m+2)) k :=
    ⟨⟨small.1,lt_of_lt_of_le small.2 (min_le_left _ _)⟩,
      f k small.1 (lt_of_lt_of_le small.2 (min_le_right _ _))⟩
  filter_upwards [translate span (lt_min pos p)] with t w
  obtain ⟨b,c,d,x,y,z,e⟩ := w
  refine ⟨b,c,d,?_,e⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl
  · exact ok _ x
  · exact ok _ y
  exact ok _ z

end VertexDecision.Ten
