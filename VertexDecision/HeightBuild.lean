import VertexDecision.HeightFan

noncomputable section
namespace VertexDecision.Branches.Stock
open Flare Cap Cap.Links DiskSection
open scoped Classical

variable {D E : Type} {m : Stock D E} {u : End E} {p : Fin 27 → Pack} {w : D → V3}
variable [Fintype D] {b : ℕ}

theorem allowance_small : (2:ℝ)^b ≤ m.allowance b u := by
  unfold allowance
  apply le_trans diskHeight.first
  linarith only [diskHeight.pos (b:=b) (d:=Fintype.card D) (k:=(m.G.region u).ncard-1)]

theorem Fan.attach_at {v : End E} {i : Fin 27} (h : m.Fan (opp v) p w)
    (a : m.away u) (e : m.G.exit u v) (k : m.slot v = m.out u i)
    (plan : m.Schedule b w) (bound : ∀ j, (p j).Sized (m.allowance b (opp v))) :
    ∃ d, m.Group u i d w ∧ d.Sized (m.allowance b u) := by
  obtain ⟨s,wall,near,other,x,y,r,t⟩ :=
    m.attach (opp v) (m.toDock.next_away a e).1
  rw [opp_opp,k,← e.1] at other r t
  have away := (m.toDock.next_away a e).2
  let W := w (m.G.port (opp v))
  have test := h.extend_at (s.pack p W).owns (plan.allowed _)
    ⟨some (.inl (some none)),near⟩
    ⟨some (.inl none),by rw [← x,← y]; rfl⟩
    (fun j => ⟨some (.inr ⟨j,none⟩),rfl⟩)
    (fun j _ ⟨l,q⟩ => ⟨some (.inr ⟨j,some l⟩),q⟩)
  have dev : (s.pack p W).Develops := by
    obtain ⟨d,pair⟩ := s.oriented
    obtain ⟨_,_,panel⟩ := s.child
    obtain ⟨_,_,parent⟩ := s.parent
    obtain ⟨d',ext⟩ := h.mount plan away bound panel x y d pair.first
    obtain ⟨d'',done,_⟩ := add_panel (pair.across ext) parent
    exact ⟨d'',done⟩
  refine ⟨s.pack p W,⟨dev,r,t,⟨none,other⟩,?_,?_,?_,?_⟩,?_⟩
  · rw [s.size,m.toDock.branch_eq e k]
    have n := h.weight
    omega
  · rw [m.toDock.branch_eq e k]
    exact test.tall
  · rw [m.toDock.branch_eq e k]
    exact test.panels
  · intro j _ cond
    rw [m.toDock.branch_eq e k] at cond
    by_cases eq : j = v.1
    · exact ⟨some (.inl (some (some ()))),eq.symm ▸ wall⟩
    · exact test.walls _ eq (cond.elim id ((m.G.same (opp v) (j,false) eq).mpr))
  · have smaller := child_smaller m.tree e
    have large : (m.G.region (opp v)).ncard ≤ (m.G.region u).ncard-1 := by omega
    have up : m.allowance b (opp v) ≤ m.allowance b u :=
      mul_le_mul_of_nonneg_left (diskHeight.mono (by omega)) (by norm_num)
    have top : Box (m.allowance b u) W := by
      have z := plan.tip (m.G.port (opp v))
      rw [m.toDock.depth_eq away] at z
      exact z.mono (mul_le_mul_of_nonneg_left (diskHeight.mono large) (by norm_num))
    have known {z : V3} (hz : Box (2^b) z) : Box (m.allowance b u) z :=
      hz.mono allowance_small
    rintro (_ | ((_ | (_ | j)) | ⟨j, _ | l⟩)) z hz
    · change triangle s.Q s.B s.E z at hz
      rw [other] at hz
      exact known (plan.side _ _ _ hz)
    · rcases hz with rfl|rfl|rfl
      · rw [x]; exact known (plan.left _ _)
      · rw [y]; exact known (plan.right _ _)
      · exact top
    · change triangle s.P s.A s.C z at hz
      rw [near] at hz
      exact known (plan.side _ _ _ hz)
    · change s.shape z at hz
      rw [wall] at hz
      exact known (plan.wall _ _ hz)
    · rcases hz with rfl|rfl|rfl
      · change Box _ (p j).A
        rw [h.left]; exact known (plan.left _ _)
      · change Box _ (p j).C
        rw [h.right]; exact known (plan.right _ _)
      · exact top
    · exact (bound j l _ hz).mono up

theorem Schedule.build (plan : m.Schedule b w) (u : End E) (a : m.away u) :
    ∃ p, m.Fan u p w ∧ ∀ i, (p i).Sized (m.allowance b u) := by
  have each (i : Fin 27) : ∃ d, m.Group u i d w ∧ d.Sized (m.allowance b u) := by
    by_cases hit : ∃ v, m.G.exit u v ∧ m.slot v = m.out u i
    · obtain ⟨v,e,k⟩ := hit
      have bound := child_smaller m.tree e
      obtain ⟨p,h,z⟩ := plan.build (opp v) (m.toDock.next_away a e).2
      exact h.attach_at a e k plan z
    · have empty (d : D) (b : d ∈ m.branch u i) : False := by
        obtain ⟨v,e,k,_⟩ := b
        exact hit ⟨v,e,k⟩
      obtain ⟨s,dev,cover,x,y,size⟩ := m.spare (m.G.port u) (m.out u i)
      exact ⟨s,⟨dev,x,y,cover,by omega,
        fun d h => (empty d h).elim,fun d h => (empty d h).elim,
        fun _ _ e => (e.elim (empty _) (empty _)).elim⟩,
        (Pack.single_size cover size (plan.side _ _)).mono allowance_small⟩
  choose p h z using each
  exact ⟨p,m.assemble_at u p w h,z⟩
termination_by (m.G.region u).ncard
decreasing_by exact bound

end VertexDecision.Branches.Stock
