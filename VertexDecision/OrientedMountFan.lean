import VertexDecision.OrientedMountDisk

noncomputable section
namespace VertexDecision.Branches.Stock
open Flare Cap Cap.Links DiskSection
open scoped Classical

variable {D E F : Type} {m : Stock D E} {u : End E} {p : Fin 27 → Pack}
    {w : D → V3} {X : End E → V3} {shape : F → V3 → Prop} {T : FaceRule}

structure FitsRule (m : Stock D E) (w : D → V3) (T : FaceRule) : Prop where
  sides : ∀ z i, T.acceptSide (m.side z i) (m.A z i) (m.C z i)
  caps : ∀ z i, T.acceptCap (m.A z i) (m.C z i) (w z)
  walls : ∀ e, e ≠ m.s → ∀ g : V3 → V2,
    (∀ x y, m.wall e x → m.wall e y → sq2 (g x-g y) = sq3 (x-y)) →
    T.allow (m.wall e) g ∨ T.allow (m.wall e) (flipPoint ∘ g)

variable [Fintype D] {b : ℕ}

theorem Fan.mount_oriented {f : F} {P A C : V3}
    {L ε : ℝ} {a c : V2} (h : m.Fan u p w) (plan : m.Schedule b w) (away : m.away u)
    (bound : ∀ i, (p i).Sized (m.allowance b u))
    (panel : FlatPanel P A C L ε a c) (l : A = m.A (m.G.port u) (m.slot u))
    (r : C = m.C (m.G.port u) (m.slot u))
    (side : triangle P A C = m.side (m.G.port u) (m.slot u))
    (v : ∀ i, Development (p i).shape)
    (ready : ∀ i, Ready (v i) (p i).outgoing (p i).A (p i).C)
    (links : ∀ i, m.BranchLinks X w u i (p i) (v i))
    (d : Development shape) (back : Backed d f P L ε)
    (rule : m.FitsRule w T) (children : ∀ i, Follows T (v i)) :
    ∃ D' : Development (diskShape (addFace shape P A C) (fun i => (p i).shape)
      A C (fun i => (p i).A) (fun i => (p i).C) (w (m.G.port u))),
      Extended d D' ((Sum.inl ∘ some) ∘ some) ∧
      Kept D' (shape f) (m.side (m.G.port u) (m.slot u)) P ∧
      m.RegionLinks X w u D' ∧ (Follows T d → Follows T D') := by
  let _ : ∀ i, Fintype (p i).Face := fun i => (p i).finite
  let R := m.allowance b u
  let k := (m.G.region u).ncard-1
  have eq : k+1 = m.depth (m.G.port u) := by
    rw [m.toDock.depth_eq away]
    have t := h.weight
    unfold k
    omega
  have tall := plan.tall (m.G.port u)
  rw [← eq] at tall
  have all (x : V3) (e : Box (2^b) x) :=
    tall.bound diskHeight.pos (plan.origin _) e diskHeight.far
  have high (i : Fin 27) : HighTip (w (m.G.port u)-(p i).A) ∧
      HighTip (w (m.G.port u)-(p i).C) ∧
      20*((27:ℝ)+1)*(1+∑ _ : (p i).Face, 4*R) ≤ (w (m.G.port u)-(p i).A).2.2 := by
    rw [h.left,h.right]
    have z := all _ (plan.left (m.G.port u) (m.out u i))
    refine ⟨z.1,(all _ (plan.right (m.G.port u) (m.out u i))).1,le_trans ?_ z.2⟩
    have small := m.toDock.depth_le (m.G.port u)
    rw [m.toDock.depth_eq away] at small
    have s : (p i).size ≤ ∑ j, (p j).size :=
      Finset.single_le_sum (f := fun j => (p j).size) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have t := h.weight
    have limit : Fintype.card (p i).Face ≤ 57*Fintype.card D := by
      rw [← Nat.card_eq_fintype_card]
      unfold Pack.size at s t
      omega
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact diskHeight.budget limit
  have rp : 0 ≤ R := mul_nonneg (by norm_num) diskHeight.pos.le
  obtain ⟨D',ext,inside,k,follows⟩ := mount_side_oriented (shape := shape) (f := f) (by decide : 0 < 27)
    (fun i => (p i).A) (fun i => (p i).C) (fun i => (p i).outgoing)
    (fun _ _ => 4*R) (fun _ _ => mul_nonneg (by norm_num) rp)
    (fun i j x y hx hy => (bound i j x hx).diameter (bound i j y hy))
    panel _ high (all _ (l.symm ▸ plan.left (m.G.port u) (m.slot u))).1 (all _ (r.symm ▸ plan.right (m.G.port u) (m.slot u))).1
    d back v ready T (by rw [side,l,r]; exact rule.sides _ _)
    (by rw [l,r]; exact rule.caps _ _) (by intro i; rw [h.left,h.right]; exact rule.caps _ _)
  refine ⟨D',ext,side ▸ k.joint,⟨?_,?_⟩,fun ok => follows ok children⟩
  · intro z hz
    by_cases e : m.G.port u = z
    · subst z
      exact h.seal l r side (fun i => (links i).side) k
    obtain ⟨j,t⟩ := m.toDock.branch_cover hz e
    exact ((links j).disk z t).lift (inside j)
  intro e ne a
  by_cases eq : m.G.port u = m.G.left e
  · have ne' : m.G.port u ≠ m.G.right e :=
      fun t => no_loop m.tree (e,false) (eq.symm.trans t)
    have b := (m.G.same u (e,false) ne).mp a
    obtain ⟨j,t⟩ := m.toDock.branch_cover b ne'
    exact ((links j).wall _ ne (.inr t)).lift (inside j)
  obtain ⟨j,t⟩ := m.toDock.branch_cover a eq
  exact ((links j).wall _ ne (.inl t)).lift (inside j)

structure OrientedLive (m : Stock D E) (T : FaceRule) (X : End E → V3) (w : D → V3)
    (u : End E) (i : Fin 27) (p : Pack) : Prop where
  group : m.Group u i p w
  placed : ∃ d : Development p.shape, Ready d p.outgoing p.A p.C ∧ Follows T d ∧ m.BranchLinks X w u i p d

theorem Fan.attach_oriented {v : End E} {i : Fin 27} (h : m.Fan (opp v) p w)
    (a : m.away u) (e : m.G.exit u v) (k : m.slot v = m.out u i)
    (plan : m.Schedule b w) (bound : ∀ j, (p j).Sized (m.allowance b (opp v)))
    (sockets : m.SocketAt X) (rule : m.FitsRule w T) (live : ∀ j, m.OrientedLive T X w (opp v) j (p j)) :
    ∃ d, m.OrientedLive T X w u i d ∧ d.Sized (m.allowance b u) := by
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
  have ok : T.allow s.shape s.copy ∨ T.allow s.shape (flipPoint ∘ s.copy) := by
    rw [wall]
    exact rule.walls v.1 (m.toDock.next_away a e).1 s.copy (by rw [← wall]; exact s.rigid)
  obtain ⟨d,pair,good⟩ := s.follow ok
  obtain ⟨_,_,panel⟩ := s.child
  obtain ⟨_,_,parent⟩ := s.parent
  have hp := sockets.corner (opp v) panel x y near
  have hq := sockets.corner v parent r t other
  choose g ready inside links using fun j => (live j).placed
  obtain ⟨d',ext,first,reg,valid⟩ := h.mount_oriented plan away bound panel x y near g ready links d pair.first rule inside
  have back := pair.across ext
  obtain ⟨d'',done,ext',atQ,_⟩ := panel_extended back parent
  have accept : T.acceptSide (triangle s.Q s.B s.E) s.B s.E := by
    rw [other,r,t]
    exact rule.sides _ _
  have yes := panel_follow done ext' accept ((valid good).rotate half _)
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
  refine ⟨s.pack p W,⟨⟨⟨d'',done⟩,r,t,⟨none,other⟩,?_,?_,?_,?_⟩,d'',done,yes,placed⟩,?_⟩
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


theorem Schedule.build_oriented (plan : m.Schedule b w) (sockets : m.SocketAt X) (rule : m.FitsRule w T)
    (u : End E) (a : m.away u) :
    ∃ p, m.Fan u p w ∧ (∀ i, m.OrientedLive T X w u i (p i)) ∧
      ∀ i, (p i).Sized (m.allowance b u) := by
  have each (i : Fin 27) : ∃ d, m.OrientedLive T X w u i d ∧ d.Sized (m.allowance b u) := by
    by_cases hit : ∃ v, m.G.exit u v ∧ m.slot v = m.out u i
    · obtain ⟨v,e,k⟩ := hit
      have bound := child_smaller m.tree e
      obtain ⟨p,h,live,z⟩ := plan.build_oriented sockets rule (opp v) (m.toDock.next_away a e).2
      exact h.attach_oriented a e k plan z sockets rule live
    · have empty (d : D) (b : d ∈ m.branch u i) : False := by
        obtain ⟨v,e,k,_⟩ := b
        exact hit ⟨v,e,k⟩
      obtain ⟨s,dev,cover,x,y,size⟩ := m.spare (m.G.port u) (m.out u i)
      have side : s.shape s.outgoing = m.side (m.G.port u) (m.out u i) := by
        obtain ⟨j,z⟩ := cover
        have one := Nat.card_eq_one_iff_unique.mp size
        exact (congrArg s.shape (one.1.elim s.outgoing j)).trans z
      obtain ⟨d,r⟩ := dev
      have all : Follows T d := by
        intro j
        rw [(Nat.card_eq_one_iff_unique.mp size).1.elim j s.outgoing]
        have take : T.acceptSide (s.shape s.outgoing) s.A s.C := by
          rw [side,x,y]
          exact rule.sides _ _
        exact take _ (d.rigid s.outgoing) r.panel
      refine ⟨s,⟨⟨⟨d,r⟩,x,y,cover,by omega,
        fun d h => (empty d h).elim,fun d h => (empty d h).elim,
        fun _ _ e => (e.elim (empty _) (empty _)).elim⟩,d,r,all,side,
        fun d h => (empty d h).elim,fun _ _ e => (e.elim (empty _) (empty _)).elim⟩,
        (Pack.single_size cover size (plan.side _ _)).mono allowance_small⟩
  choose p h z using each
  exact ⟨p,m.assemble_at u p w (fun i => (h i).group),h,z⟩
termination_by (m.G.region u).ncard
decreasing_by exact bound

end VertexDecision.Branches.Stock
