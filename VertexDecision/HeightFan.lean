import VertexDecision.DiskHeight

noncomputable section
namespace VertexDecision.Branches.Stock
open Flare Cap Cap.Links DiskSection
open scoped Classical

variable {D E : Type}
variable (m : Stock D E)

theorem assemble_at [Fintype D] (u : End E)
    (p : Fin 27 → Pack) (w : D → V3)
    (h : ∀ i, m.Group u i (p i) w) : m.Fan u p w := by
  refine ⟨fun i => (h i).develops,fun i => (h i).left,fun i => (h i).right,
    fun i => (h i).side,?_,?_,?_,?_⟩
  · have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).weight)
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at sum
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at sum
    have bound := m.toDock.branch_bound u
    omega
  · intro d a n
    obtain ⟨i,t⟩ := m.toDock.branch_cover a n
    exact (h i).tall d t
  · intro d a n i
    obtain ⟨j,t⟩ := m.toDock.branch_cover a n
    exact ⟨j,(h j).panels d t i⟩
  · intro e ne a
    by_cases eq : m.G.port u = m.G.left e
    · have ne' : m.G.port u ≠ m.G.right e :=
        fun t => no_loop m.tree (e,false) (eq.symm.trans t)
      have b := (m.G.same u (e,false) ne).mp a
      obtain ⟨j,t⟩ := m.toDock.branch_cover b ne'
      exact ⟨j,(h j).walls _ ne (.inr t)⟩
    · obtain ⟨j,t⟩ := m.toDock.branch_cover a eq
      exact ⟨j,(h j).walls _ ne (.inl t)⟩

variable {m} {u : End E} {p : Fin 27 → Pack} {w : D → V3}

theorem Fan.extend_at (h : m.Fan u p w) (owns : (V3 → Prop) → Prop)
    (allowed : (m.tip (m.G.port u)).allowed (w (m.G.port u)))
    (incoming : owns (m.side (m.G.port u) (m.slot u)))
    (first : owns (triangle (m.A (m.G.port u) (m.slot u)) (m.C (m.G.port u) (m.slot u)) (w (m.G.port u))))
    (tops : ∀ i, owns (triangle (p i).A (p i).C (w (m.G.port u))))
    (inside : ∀ i f, (p i).owns f → owns f) :
    m.Extent u owns w := by
  refine ⟨?_,?_,?_⟩
  · intro d a
    by_cases e : m.G.port u = d
    · subst d
      exact allowed
    · exact h.tall d a e
  · intro d a i
    by_cases e : m.G.port u = d
    · subst d
      by_cases eq : i = m.slot u
      · exact eq.symm ▸ And.intro incoming first
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eq
        have k := tops j
        rw [h.left,h.right] at k
        exact ⟨inside _ _ (h.side j),k⟩
    · obtain ⟨j,x,y⟩ := h.panels d a e i
      exact ⟨inside _ _ x,inside _ _ y⟩
  · intro e ne a
    obtain ⟨j,k⟩ := h.walls e ne a
    exact inside _ _ k

variable [Fintype D] {b : ℕ}

structure Schedule (m : Stock D E) (b : ℕ) (w : D → V3) : Prop where
  origin : ∀ d, Box (2^b) (m.tip d).O
  left : ∀ d i, Box (2^b) (m.A d i)
  right : ∀ d i, Box (2^b) (m.C d i)
  side : ∀ d i x, m.side d i x → Box (2^b) x
  wall : ∀ e x, m.wall e x → Box (2^b) x
  allowed : ∀ d, (m.tip d).allowed (w d)
  tall : ∀ d, Tall (m.tip d).O (w d) (diskHeight b (Fintype.card D) (m.depth d))
  tip : ∀ d, Box (4*diskHeight b (Fintype.card D) (m.depth d)) (w d)

def allowance (m : Stock D E) (b : ℕ) (u : End E) :=
  4*diskHeight b (Fintype.card D) ((m.G.region u).ncard-1)

theorem Fan.mount {F : Type} {shape : F → V3 → Prop} {f : F} {P A C : V3}
    {L ε : ℝ} {a c : V2} (h : m.Fan u p w) (plan : m.Schedule b w) (away : m.away u)
    (bound : ∀ i, (p i).Sized (m.allowance b u))
    (panel : FlatPanel P A C L ε a c) (l : A = m.A (m.G.port u) (m.slot u))
    (r : C = m.C (m.G.port u) (m.slot u))
    (d : Development shape) (back : Backed d f P L ε) :
    ∃ D' : Development (diskShape (addFace shape P A C) (fun i => (p i).shape)
      A C (fun i => (p i).A) (fun i => (p i).C) (w (m.G.port u))),
        Extended d D' ((Sum.inl ∘ some) ∘ some) := by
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
  choose v ready using h.develops
  have rp : 0 ≤ R := mul_nonneg (by norm_num) diskHeight.pos.le
  obtain ⟨D',ext,_⟩ := mount_side_at (shape := shape) (f := f) (by decide : 0 < 27)
    (fun i => (p i).A) (fun i => (p i).C) (fun i => (p i).outgoing)
    (fun _ _ => 4*R) (fun _ _ => mul_nonneg (by norm_num) rp)
    (fun i j x y hx hy => (bound i j x hx).diameter (bound i j y hy))
    panel _ high (all _ (l.symm ▸ plan.left (m.G.port u) (m.slot u))).1 (all _ (r.symm ▸ plan.right (m.G.port u) (m.slot u))).1
    d back v ready
  exact ⟨D',ext⟩

end VertexDecision.Branches.Stock
