import VertexDecision.KeptFan

noncomputable section
namespace VertexDecision.Branches.Stock
open Flare Cap Cap.Links DiskSection
open scoped Classical

variable {D E : Type} {m : Stock D E} {u : End E} {p : Fin 27 → Pack} {w : D → V3}
    {X : End E → V3}

theorem SocketAt.corner (h : m.SocketAt X) (v : End E)
    {P A C : V3} {L ε : ℝ} {a c : V2} (q : FlatPanel P A C L ε a c)
    (l : A = m.A (m.G.port v) (m.slot v)) (r : C = m.C (m.G.port v) (m.slot v))
    (side : triangle P A C = m.side (m.G.port v) (m.slot v)) : P = X v := by
  have e := h v
  rw [← l,← r,← side] at e
  have mem : triangle (X v) A C P := by rw [e]; exact .inl rfl
  have aux (x : V2) (pos : 0 < x.1) : sq2 x ≠ sq3 (0 : V3) := by
    simp only [sq2,sq3,dot2,dot3,Prod.fst_zero,Prod.snd_zero]
    nlinarith [sq_pos_of_pos pos,sq_nonneg x.2]
  rcases mem with hit|hit|hit
  · exact hit
  · have z := q.left
    rw [hit,sub_self] at z
    exact (aux a q.pos z).elim
  · have z := q.right
    rw [hit,sub_self] at z
    exact (aux c (q.vertical.symm ▸ q.pos) z).elim

theorem two_ends (v : End E) (b : Bool) : (v.1,b) = v ∨ (v.1,b) = opp v := by
  rcases v with ⟨i,j⟩
  cases j <;> cases b <;> first | exact .inl rfl | exact .inr rfl

structure Live (m : Stock D E) (X : End E → V3) (w : D → V3)
    (u : End E) (i : Fin 27) (p : Pack) : Prop where
  group : m.Group u i p w
  placed : ∃ d : Development p.shape, Ready d p.outgoing p.A p.C ∧ m.BranchLinks X w u i p d

variable [Fintype D] {b : ℕ}

theorem Fan.attach_kept {v : End E} {i : Fin 27} (h : m.Fan (opp v) p w)
    (a : m.away u) (e : m.G.exit u v) (k : m.slot v = m.out u i)
    (plan : m.Schedule b w) (bound : ∀ j, (p j).Sized (m.allowance b (opp v)))
    (sockets : m.SocketAt X) (live : ∀ j, m.Live X w (opp v) j (p j)) :
    ∃ d, m.Live X w u i d ∧ d.Sized (m.allowance b u) := by
  obtain ⟨s,wall,near,other,x,y,r,t⟩ :=
    m.attach (opp v) (m.toDock.next_away a e).1
  rw [opp_edge] at wall
  rw [opp_opp] at other r t
  have away := (m.toDock.next_away a e).2
  let W := w (m.G.port (opp v))
  have test := h.extend_at (s.pack p W).owns (plan.allowed _)
    ⟨some (.inl (some none)),near⟩
    ⟨some (.inl none),by rw [← x,← y]; rfl⟩
    (fun j => ⟨some (.inr ⟨j,none⟩),rfl⟩)
    (fun j _ ⟨l,q⟩ => ⟨some (.inr ⟨j,some l⟩),q⟩)
  obtain ⟨d,pair⟩ := s.oriented
  obtain ⟨_,_,panel⟩ := s.child
  obtain ⟨_,_,parent⟩ := s.parent
  have hp := sockets.corner (opp v) panel x y near
  have hq := sockets.corner v parent r t other
  choose g ready links using fun j => (live j).placed
  obtain ⟨d',ext,first,reg⟩ := h.mount_kept plan away bound panel x y near g ready links d pair.first
  have back := pair.across ext
  obtain ⟨d'',done,ext',atQ,_⟩ := panel_extended back parent
  have carry : Carries d' d'' :=
    (half.carries (d.place () s.Q) d').trans ext'.carries
  have ends : m.WallEnds X d'' v.1 := by
    intro b
    rcases two_ends v b with f|f
    · rw [f,← wall,← other,← hq]
      refine ⟨some (.inl (some (some ()))),none,rfl,rfl,s.second,.inl rfl,?_⟩
      exact (congrFun (ext'.old _) s.Q).trans (back.atOrigin.trans atQ.symm)
    · rw [f,← wall,← hp]
      exact carry first
  rw [k,← e.1] at other r t
  have placed : m.BranchLinks X w u i (s.pack p W) d'' := by
    refine ⟨other,?_,?_⟩
    · rw [m.toDock.branch_eq e k]
      exact (reg.lift carry).disk
    · intro j _ cond
      rw [m.toDock.branch_eq e k] at cond
      by_cases eq : j = v.1
      · rwa [eq]
      exact (reg.lift carry).wall _ eq (cond.elim id ((m.G.same (opp v) (j,false) eq).mpr))
  refine ⟨s.pack p W,⟨⟨⟨d'',done⟩,r,t,⟨none,other⟩,?_,?_,?_,?_⟩,d'',done,placed⟩,?_⟩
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


theorem Schedule.build_kept (plan : m.Schedule b w) (sockets : m.SocketAt X)
    (u : End E) (a : m.away u) :
    ∃ p, m.Fan u p w ∧ (∀ i, m.Live X w u i (p i)) ∧
      ∀ i, (p i).Sized (m.allowance b u) := by
  have each (i : Fin 27) : ∃ d, m.Live X w u i d ∧ d.Sized (m.allowance b u) := by
    by_cases hit : ∃ v, m.G.exit u v ∧ m.slot v = m.out u i
    · obtain ⟨v,e,k⟩ := hit
      have bound := child_smaller m.tree e
      obtain ⟨p,h,live,z⟩ := plan.build_kept sockets (opp v) (m.toDock.next_away a e).2
      exact h.attach_kept a e k plan z sockets live
    · have empty (d : D) (b : d ∈ m.branch u i) : False := by
        obtain ⟨v,e,k,_⟩ := b
        exact hit ⟨v,e,k⟩
      obtain ⟨s,dev,cover,x,y,size⟩ := m.spare (m.G.port u) (m.out u i)
      have side : s.shape s.outgoing = m.side (m.G.port u) (m.out u i) := by
        obtain ⟨j,z⟩ := cover
        have one := Nat.card_eq_one_iff_unique.mp size
        exact (congrArg s.shape (one.1.elim s.outgoing j)).trans z
      obtain ⟨d,r⟩ := dev
      refine ⟨s,⟨⟨⟨d,r⟩,x,y,cover,by omega,
        fun d h => (empty d h).elim,fun d h => (empty d h).elim,
        fun _ _ e => (e.elim (empty _) (empty _)).elim⟩,d,r,side,
        fun d h => (empty d h).elim,fun _ _ e => (e.elim (empty _) (empty _)).elim⟩,
        (Pack.single_size cover size (plan.side _ _)).mono allowance_small⟩
  choose p h z using each
  exact ⟨p,m.assemble_at u p w (fun i => (h i).group),h,z⟩
termination_by (m.G.region u).ncard
decreasing_by exact bound

end VertexDecision.Branches.Stock
