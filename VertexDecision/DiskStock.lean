import VertexDecision.DiskDock

noncomputable section
namespace VertexDecision.Branches
open Flare Cap Cap.Links DiskSection
open scoped Classical

variable {D E : Type}

def Pack.owns (p : Pack) (f : V3 → Prop) := ∃ i, p.shape i = f

abbrev Pack.size (p : Pack) := Nat.card p.Face

theorem Filler.size (s : Filler) (p : Fin 27 → Pack) (W : V3) :
    (s.pack p W).size = (∑ i, (p i).size) + 31 := by
  let _ : ∀ i, Fintype (p i).Face := fun i => (p i).finite
  change Nat.card (Option (Option (Option Unit) ⊕ (Σ i, Option (p i).Face))) = _
  simp only [Finite.card_option,Nat.card_sum,Nat.card_sigma,Finset.sum_add_distrib,Pack.size]
  simp
  omega

structure Stock (D E : Type) extends Dock D E where
  tip : D → TipChoice
  A : D → Index → V3
  C : D → Index → V3
  side : D → Index → V3 → Prop
  wall : E → V3 → Prop
  spare : ∀ d i, ∃ p : Pack, p.Develops ∧ p.owns (side d i) ∧
    p.A = A d i ∧ p.C = C d i ∧ p.size = 1
  attach : ∀ u : End E, u.1 ≠ s → ∃ f : Filler,
    f.shape = wall u.1 ∧ triangle f.P f.A f.C = side (G.port u) (slot u) ∧
    triangle f.Q f.B f.E = side (G.port (opp u)) (slot (opp u)) ∧
    f.A = A (G.port u) (slot u) ∧ f.C = C (G.port u) (slot u) ∧
    f.B = A (G.port (opp u)) (slot (opp u)) ∧ f.E = C (G.port (opp u)) (slot (opp u))

namespace Stock

variable (m : Stock D E)
def crown (d : D) (i : Index) (W : V3) := triangle (m.A d i) (m.C d i) W

structure Group (u : End E) (j : Fin 27) (p : Pack) (w : D → V3) : Prop where
  develops : p.Develops
  left : p.A = m.A (m.G.port u) (m.out u j)
  right : p.C = m.C (m.G.port u) (m.out u j)
  side : p.owns (m.side (m.G.port u) (m.out u j))
  weight : p.size ≤ 1 + 57*(m.branch u j).ncard
  tall : ∀ d ∈ m.branch u j, (m.tip d).allowed (w d)
  panels : ∀ d ∈ m.branch u j, ∀ i, p.owns (m.side d i) ∧ p.owns (m.crown d i (w d))
  walls : ∀ e, e ≠ u.1 → (m.G.left e ∈ m.branch u j ∨ m.G.right e ∈ m.branch u j) →
    p.owns (m.wall e)

structure Fan (u : End E) (p : Fin 27 → Pack) (w : D → V3) : Prop where
  develops : ∀ i, (p i).Develops
  left : ∀ i, (p i).A = m.A (m.G.port u) (m.out u i)
  right : ∀ i, (p i).C = m.C (m.G.port u) (m.out u i)
  side : ∀ i, (p i).owns (m.side (m.G.port u) (m.out u i))
  weight : (∑ i, (p i).size) + 30 ≤ 57*(m.G.region u).ncard
  tall : ∀ d ∈ m.G.region u, m.G.port u ≠ d → (m.tip d).allowed (w d)
  panels : ∀ d ∈ m.G.region u, m.G.port u ≠ d → ∀ i,
    ∃ j, (p j).owns (m.side d i) ∧ (p j).owns (m.crown d i (w d))
  walls : ∀ e, e ≠ u.1 → m.G.left e ∈ m.G.region u → ∃ j, (p j).owns (m.wall e)

theorem assemble_fan [Fintype D] (u : End E)
    (p : Fin 27 → Pack) (w : Fin 27 → D → V3)
    (h : ∀ i, m.Group u i (p i) (w i)) : ∃ v, m.Fan u p v := by
  let v (d : D) := if e : ∃ i, d ∈ m.branch u i then w e.choose d else 0
  have val (d : D) (i : Fin 27) (a : d ∈ m.branch u i) : v d = w i d := by
    have e : ∃ i, d ∈ m.branch u i := ⟨i,a⟩
    simp [v,e,m.toDock.branch_uniq e.choose_spec a]
  refine ⟨v,fun i => (h i).develops,fun i => (h i).left,fun i => (h i).right,
    fun i => (h i).side,?_,?_,?_,?_⟩
  · have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).weight)
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at sum
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at sum
    have bound := m.toDock.branch_bound u
    omega
  · intro d a n
    obtain ⟨i,t⟩ := m.toDock.branch_cover a n
    rw [val d i t]
    exact (h i).tall d t
  · intro d a n i
    obtain ⟨j,t⟩ := m.toDock.branch_cover a n
    rw [val d j t]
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

structure Extent (u : End E) (owns : (V3 → Prop) → Prop) (w : D → V3) : Prop where
  tall : ∀ d ∈ m.G.region u, (m.tip d).allowed (w d)
  panels : ∀ d ∈ m.G.region u, ∀ i, owns (m.side d i) ∧ owns (m.crown d i (w d))
  walls : ∀ e, e ≠ u.1 → m.G.left e ∈ m.G.region u → owns (m.wall e)

variable {m} {u : End E} {p : Fin 27 → Pack} {w : D → V3}

theorem Fan.extend (h : m.Fan u p w) (owns : (V3 → Prop) → Prop) {W : V3}
    (allowed : (m.tip (m.G.port u)).allowed W)
    (incoming : owns (m.side (m.G.port u) (m.slot u)))
    (first : owns (triangle (m.A (m.G.port u) (m.slot u)) (m.C (m.G.port u) (m.slot u)) W))
    (tops : ∀ i, owns (triangle (p i).A (p i).C W))
    (inside : ∀ i f, (p i).owns f → owns f) :
    ∃ v, m.Extent u owns v := by
  let v (d : D) := if m.G.port u = d then W else w d
  refine ⟨v,?_,?_,?_⟩
  · intro d a
    by_cases e : m.G.port u = d
    · subst d
      simpa [v] using allowed
    · simpa [v,e] using h.tall d a e
  · intro d a i
    by_cases e : m.G.port u = d
    · subst d
      simp only [v,ite_true]
      by_cases eq : i = m.slot u
      · exact eq.symm ▸ And.intro incoming first
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eq
        have k := tops j
        rw [h.left,h.right] at k
        exact ⟨inside _ _ (h.side j),k⟩
    · obtain ⟨j,x,y⟩ := h.panels d a e i
      rw [show v d = w d by simp [v,e]]
      exact ⟨inside _ _ x,inside _ _ y⟩
  · intro e ne a
    obtain ⟨j,k⟩ := h.walls e ne a
    exact inside _ _ k

theorem Fan.enclose (h : m.Fan u p w) (s : Filler)
    (near : triangle s.P s.A s.C = m.side (m.G.port u) (m.slot u))
    (a : s.A = m.A (m.G.port u) (m.slot u)) (c : s.C = m.C (m.G.port u) (m.slot u)) :
    ∃ W v, (s.pack p W).Develops ∧ m.Extent u (s.pack p W).owns v := by
  obtain ⟨W,allowed,dev⟩ := (m.tip (m.G.port u)).choose (s.high (by decide) p h.develops _)
  have own := h.extend (s.pack p W).owns allowed
    ⟨some (.inl (some none)),near⟩
    ⟨some (.inl none),by rw [← a,← c]; rfl⟩
    (fun i => ⟨some (.inr ⟨i,none⟩),rfl⟩)
    (fun i _ ⟨j,e⟩ => ⟨some (.inr ⟨i,some j⟩),e⟩)
  obtain ⟨v,e⟩ := own
  exact ⟨W,v,dev,e⟩

theorem Fan.attach {v : End E} {i : Fin 27} (h : m.Fan (opp v) p w)
    (a : m.away u) (e : m.G.exit u v) (k : m.slot v = m.out u i) :
    ∃ d z, m.Group u i d z := by
  obtain ⟨s,wall,near,other,x,y,r,t⟩ :=
    m.attach (opp v) (m.toDock.next_away a e).1
  rw [opp_opp,k,← e.1] at other r t
  obtain ⟨W,z,dev,test⟩ := h.enclose s near x y
  refine ⟨s.pack p W,z,dev,r,t,⟨none,other⟩,?_,?_,?_,?_⟩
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

variable (m) [Fintype D]

theorem build (u : End E) (a : m.away u) : ∃ p w, m.Fan u p w := by
  have each (i : Fin 27) : ∃ d z, m.Group u i d z := by
    by_cases hit : ∃ v, m.G.exit u v ∧ m.slot v = m.out u i
    · obtain ⟨v,e,k⟩ := hit
      have bound := child_smaller m.tree e
      obtain ⟨p,w,h⟩ := build (opp v) (m.toDock.next_away a e).2
      exact h.attach a e k
    · have empty (d : D) (b : d ∈ m.branch u i) : False := by
        obtain ⟨v,e,k,_⟩ := b
        exact hit ⟨v,e,k⟩
      obtain ⟨s,dev,cover,x,y,size⟩ := m.spare (m.G.port u) (m.out u i)
      exact ⟨s,fun _ => 0,dev,x,y,cover,by omega,
        fun d h => (empty d h).elim,fun d h => (empty d h).elim,
        fun _ _ e => (e.elim (empty _) (empty _)).elim⟩
  choose p w h using each
  obtain ⟨z,t⟩ := m.assemble_fan u p w h
  exact ⟨p,z,t⟩
termination_by (m.G.region u).ncard
decreasing_by exact bound

end Stock
end VertexDecision.Branches
