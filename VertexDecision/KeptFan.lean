import VertexDecision.Kept

noncomputable section
namespace VertexDecision.Branches.Stock
open Flare Cap Cap.Links DiskSection
open scoped Classical

variable {D E F : Type} {m : Stock D E} {u : End E} {p : Fin 27 → Pack} {w : D → V3}
    {shape : F → V3 → Prop} {X : End E → V3}

def SocketAt (m : Stock D E) (X : End E → V3) :=
  ∀ v : End E, triangle (X v) (m.A (m.G.port v) (m.slot v)) (m.C (m.G.port v) (m.slot v)) =
    m.side (m.G.port v) (m.slot v)

structure Around (m : Stock D E) (w : D → V3) (d : Development shape) (z : D) : Prop where
  edges : ∀ i, Kept d (m.side z i) (m.crown z i (w z)) (m.A z i) ∧
    Kept d (m.side z i) (m.crown z i (w z)) (m.C z i)
  tips : ∀ i j, Kept d (m.crown z i (w z)) (m.crown z j (w z)) (w z)

def WallEnds (m : Stock D E) (X : End E → V3) (d : Development shape) (e : E) :=
  ∀ b : Bool, Kept d (m.wall e) (m.side (m.G.port (e,b)) (m.slot (e,b))) (X (e,b))

structure RegionLinks (m : Stock D E) (X : End E → V3) (w : D → V3)
    (u : End E) (d : Development shape) : Prop where
  disk : ∀ z ∈ m.G.region u, m.Around w d z
  wall : ∀ e, e ≠ u.1 → m.G.left e ∈ m.G.region u → m.WallEnds X d e

structure BranchLinks (m : Stock D E) (X : End E → V3) (w : D → V3)
    (u : End E) (i : Fin 27) (p : Pack) (d : Development p.shape) : Prop where
  side : p.shape p.outgoing = m.side (m.G.port u) (m.out u i)
  disk : ∀ z ∈ m.branch u i, m.Around w d z
  wall : ∀ e, e ≠ u.1 → (m.G.left e ∈ m.branch u i ∨ m.G.right e ∈ m.branch u i) →
    m.WallEnds X d e

variable {H : Type} {other : H → V3 → Prop} {d : Development shape} {v : Development other}

theorem Around.lift {z : D} (a : m.Around w d z) (k : Carries d v) : m.Around w v z :=
  ⟨fun i => ⟨k (a.edges i).1,k (a.edges i).2⟩,fun i j => k (a.tips i j)⟩

theorem WallEnds.lift {e : E} (a : m.WallEnds X d e) (k : Carries d v) : m.WallEnds X v e :=
  fun b => k (a b)

theorem RegionLinks.lift (a : m.RegionLinks X w u d) (k : Carries d v) : m.RegionLinks X w u v :=
  ⟨fun z h => (a.disk z h).lift k,fun e ne b => (a.wall e ne b).lift k⟩

theorem Fan.seal {A C P : V3} (h : m.Fan u p w)
    (l : A = m.A (m.G.port u) (m.slot u)) (r : C = m.C (m.G.port u) (m.slot u))
    (side : triangle P A C = m.side (m.G.port u) (m.slot u))
    (outgoing : ∀ i, (p i).shape (p i).outgoing = m.side (m.G.port u) (m.out u i))
    {wall : V3 → Prop}
    (k : Mounted d wall P A C (w (m.G.port u)) (fun i => (p i).shape (p i).outgoing)
      (fun i => (p i).A) (fun i => (p i).C)) :
    m.Around w d (m.G.port u) := by
  subst A C
  constructor
  · intro i
    by_cases e : i = m.slot u
    · subst i
      rw [← side]
      exact k.incoming
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    have z := k.ends j
    rw [outgoing,h.left,h.right] at z
    exact z
  have cap (j : Fin 27) :
      Kept d (m.crown (m.G.port u) (m.slot u) (w (m.G.port u)))
        (m.crown (m.G.port u) (m.out u j) (w (m.G.port u))) (w (m.G.port u)) := by
    have z := k.hub j
    rw [h.left,h.right] at z
    exact z
  intro i j
  by_cases e : i = m.slot u
  · subst i
    by_cases e : j = m.slot u
    · subst j
      obtain ⟨a,_,x,_,ha,_,_⟩ := cap 0
      exact ⟨a,a,x,x,ha,ha,rfl⟩
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq e
    exact cap l
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq e
  by_cases e : j = m.slot u
  · subst j; exact (cap l).symm
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
  have z := k.tips l j
  simp only [h.left,h.right] at z
  exact z

variable [Fintype D] {b : ℕ}

theorem Fan.mount_kept {f : F} {P A C : V3}
    {L ε : ℝ} {a c : V2} (h : m.Fan u p w) (plan : m.Schedule b w) (away : m.away u)
    (bound : ∀ i, (p i).Sized (m.allowance b u))
    (panel : FlatPanel P A C L ε a c) (l : A = m.A (m.G.port u) (m.slot u))
    (r : C = m.C (m.G.port u) (m.slot u))
    (side : triangle P A C = m.side (m.G.port u) (m.slot u))
    (v : ∀ i, Development (p i).shape)
    (ready : ∀ i, Ready (v i) (p i).outgoing (p i).A (p i).C)
    (links : ∀ i, m.BranchLinks X w u i (p i) (v i))
    (d : Development shape) (back : Backed d f P L ε) :
    ∃ D' : Development (diskShape (addFace shape P A C) (fun i => (p i).shape)
      A C (fun i => (p i).A) (fun i => (p i).C) (w (m.G.port u))),
      Extended d D' ((Sum.inl ∘ some) ∘ some) ∧
      Kept D' (shape f) (m.side (m.G.port u) (m.slot u)) P ∧
      m.RegionLinks X w u D' := by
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
  obtain ⟨D',ext,inside,k⟩ := mount_side_kept (shape := shape) (f := f) (by decide : 0 < 27)
    (fun i => (p i).A) (fun i => (p i).C) (fun i => (p i).outgoing)
    (fun _ _ => 4*R) (fun _ _ => mul_nonneg (by norm_num) rp)
    (fun i j x y hx hy => (bound i j x hx).diameter (bound i j y hy))
    panel _ high (all _ (l.symm ▸ plan.left (m.G.port u) (m.slot u))).1 (all _ (r.symm ▸ plan.right (m.G.port u) (m.slot u))).1
    d back v ready
  refine ⟨D',ext,side ▸ k.joint,?_,?_⟩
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

end VertexDecision.Branches.Stock
