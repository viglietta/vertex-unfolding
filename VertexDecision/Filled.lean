import VertexDecision.Compatible

noncomputable section
namespace VertexDecision.Trace.Build
open VertexDecision.Array

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : Socket}
    {z : Main Q} {g : GridPieces (n+3*m)} {t : Dart Q}

theorem grid_filled (h : GridHit Q g s t) :
    (graph Q).endAt t = .inl g ∧ socket Q t = s := by
  cases h with
  | external p e =>
    subst g
    simp only [graph,Cap.Links.endAt,socket,growthDart,signed,ite_true,Sum.elim_inl,leftEnd,
      leftFlag,grow,(Branch.root _).mpr (show Branch.start p.kind p.left = _ from rfl)]
    simp
  | internal e b eq =>
    have target : g = ⟨g.1,atSide (lattice g.1) e b⟩ := by rw [eq]
    have d : padAt g = (atSide (lattice g.1) e b).val := congrArg Subtype.val eq.symm
    rw [d]
    constructor
    · conv_rhs => rw [target]
      cases b <;> rfl
    · cases b <;> rfl

theorem limb_filled {p : Tap Q} {i : Branch p.kind p.left} (h : LimbHit p i s t) :
    (graph Q).endAt t = .inr ⟨p,i⟩ ∧ socket Q t = s := by
  cases h with
  | incoming => exact ⟨rfl,rfl⟩
  | outgoing j u =>
    simp [graph,Cap.Links.endAt,socket,growthDart,signed,leftEnd,leftFlag,grow,u]
  | tie e b eq =>
    rw [← eq]
    cases b <;> exact ⟨rfl,rfl⟩

theorem grid_full (g : GridPieces (n+3*m)) (a : (latticeDesc Q g).occupied s = true) :
    ∃ t, GridHit Q g s t := by
  cases s with
  | face w =>
    rcases (bond_grid g w).mp a with h|⟨p,u,v,o,x,y⟩
    · have e := (tilesOf _ _ _).at_site _ _ h
      let b : Pad (n+3*m) designs (node g.1) := ⟨_,e.2.1⟩
      rcases (selected g.2 b).mp h with ⟨i,⟨l,r⟩|⟨l,r⟩⟩
      · have d := GridHit.internal (Q := Q) (g := g) i true l
        rw [show atSide (lattice g.1) i (!true) = b from r] at d
        simpa only [b,dir_back] using (show ∃ t, GridHit Q g
          (.face (direction (padAt g) b.val)) t from ⟨_,d⟩)
      · have d := GridHit.internal (Q := Q) (g := g) i false r
        rw [show atSide (lattice g.1) i (!false) = b from l] at d
        simpa only [b,dir_back] using (show ∃ t, GridHit Q g
          (.face (direction (padAt g) b.val)) t from ⟨_,d⟩)
    · obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp u
      let z : Tap Q := ⟨p,d,v,hd⟩
      have own : g.1 = z.owner := node_unique (o.trans z.owner_eq.symm)
      have eq : z.host = g := by
        obtain ⟨c,b⟩ := g
        change c = z.owner at own
        subst c
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext x.symm))
      have hit := GridHit.external (Q := Q) (g := g) z eq
      have ok : endIn z = w := by
        change direction (p.point 46) (p.point 45) = w
        rw [← x,← y,dir_back]
      rw [ok] at hit
      exact ⟨_,hit⟩
  | _ => contradiction

theorem limb_full {p : Tap Q} {i : Branch p.kind p.left} (k : ℝ)
    (h : (describe Q k (.inr ⟨p,i⟩)).occupied s = true) : ∃ t, LimbHit p i s t := by
  rcases Branch.complete i (p.rise k) p.skew p.dev.long s h with rfl|⟨u,rfl⟩|⟨j,v,rfl⟩
  · exact ⟨_,.incoming⟩
  · obtain ⟨e,t⟩ := Tap.source p (Branch.end_only u)
    generalize q : p.left = b at t
    subst p
    exact ⟨_,.tie e b (by rw [Branch.at_tie u]; rfl)⟩
  · exact ⟨_,.outgoing j v⟩

theorem filled (Q : Fin m → Equation (Fin n)) (k : ℝ) (z : Main Q) (s : Socket) :
    (describe Q k z).occupied s = true ↔ ∃ i, (graph Q).endAt i = z ∧ socket Q i = s := by
  constructor
  · intro h
    rcases z with g|⟨p,i⟩
    · obtain ⟨_,t⟩ := grid_full (Q := Q) g h
      exact ⟨_,grid_filled t⟩
    · obtain ⟨_,a⟩ := limb_full (p := p) (i := i) k h
      exact ⟨_,limb_filled a⟩
  · rintro ⟨i,rfl,rfl⟩
    rcases i with i|i
    · exact (matching Q k i).both.1
    · exact (matching Q k i).both.2

end VertexDecision.Trace.Build
