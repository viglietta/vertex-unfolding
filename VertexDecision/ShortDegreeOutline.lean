import VertexDecision.ShortDegreeOrder

noncomputable section
namespace VertexDecision.Cap.Blocks.Cycles
open scoped Classical
open Short

variable {Z F V W : Type} {D : Blocks Z F V W} (C : D.Cycles)

def vertex (s : Side D.Chip) := D.atRank (D.block s.2.val) (x (C.area s.2) (C.num s.2) s.1)

@[simp] theorem region (s : Side D.Chip) : D.block (C.vertex s) = D.block s.2.val :=
  D.atRank_block _ _

theorem vertex_rank (s : Side D.Chip) :
    C.rank (C.vertex s) = x (C.area s.2) (C.num s.2) s.1 :=
  C.index (bound (C.good _) _)

theorem turn_rank (s : Side D.Chip) :
    C.rank (C.vertex (turn s)) = y (C.area s.2) (C.num s.2) s.1 := C.vertex_rank (turn s)

theorem corner_inj (t : D.Chip) :
    Function.Injective (fun i => D.start (C.vertex (i,t))) := by
  intro i j e
  have h := D.distinct _ _ ((C.region (i,t)).trans (C.region (j,t)).symm) e
  have r := congrArg C.rank h
  rw [C.vertex_rank,C.vertex_rank] at r
  exact Short.corners (C.good t) r

theorem edge_inj {s t : Side D.Chip} (h : C.vertex s = C.vertex t)
    (g : C.vertex (turn s) = C.vertex (turn t)) : s=t := by
  have b := (C.region s).symm.trans ((congrArg D.block h).trans (C.region t))
  have a : C.area s.2 = C.area t.2 := congrArg C.size b
  have p := congrArg C.rank h
  have q := congrArg C.rank g
  have hs := C.good s.2
  rw [C.vertex_rank,C.vertex_rank,a] at p
  rw [C.turn_rank,C.turn_rank,a] at q
  rw [a] at hs
  have e := Short.distinct hs (C.good t.2) s.1 t.1 p q
  exact Prod.ext e.2 (C.chip_unique b e.1)

def outer (s : Side D.Chip) := C.vertex (turn s) = D.next (C.vertex s)

theorem outer_iff (s : Side D.Chip) :
    C.outer s ↔ follows (C.area s.2) (x (C.area s.2) (C.num s.2) s.1)
      (y (C.area s.2) (C.num s.2) s.1) := by
  rw [← C.vertex_rank s,← C.turn_rank s]
  have a := C.next_rank (C.vertex s)
  rw [C.region] at a
  unfold outer area
  constructor
  · intro h
    rwa [h]
  · intro h
    apply C.unique (by rw [D.same,C.region,C.region]; rfl)
    have q := C.before (C.vertex (turn s))
    have p := C.before (D.next (C.vertex s))
    rw [D.same,C.region] at p
    rw [C.region] at q
    change C.rank (C.vertex (turn s)) < C.size (D.block s.2.val) at q
    unfold follows at *
    omega

theorem border_exists (z : Z) : ∃ s, C.vertex s = z ∧ C.outer s := by
  obtain ⟨k,h,a,g,t⟩ := Short.boundary (C.enough (D.block z)) _ (C.before z)
  obtain ⟨f,b,r⟩ := C.chip h
  refine ⟨(a,f),C.unique (by rw [C.region];exact b) ?_,(C.outer_iff _).mpr ?_⟩
  · rw [C.vertex_rank]
    simpa only [area,b,r] using (show x (C.size (D.block z)) k a = C.rank z from g)
  · simp only [area,b,r,g]
    exact t

def border (z : Z) := (C.border_exists z).choose

theorem border_vertex (z : Z) : C.vertex (C.border z) = z := (C.border_exists z).choose_spec.1

theorem border_outer (z : Z) : C.outer (C.border z) := (C.border_exists z).choose_spec.2

theorem border_turn (z : Z) : C.vertex (turn (C.border z)) = D.next z :=
  (C.border_outer z).trans (congrArg _ (C.border_vertex _))

theorem border_unique (s : Side D.Chip) (h : C.outer s) : C.border (C.vertex s) = s :=
  C.edge_inj (C.border_vertex _) ((C.border_turn _).trans h.symm)

theorem inner_exists (s : Side D.Chip) (h : ¬C.outer s) :
    ∃ t, C.vertex t = C.vertex (turn s) ∧ C.vertex (turn t) = C.vertex s ∧ ¬C.outer t := by
  obtain ⟨j,k,b,u,v,w⟩ := Short.opposite (C.good s.2) s.1 (mt (C.outer_iff s).mpr h)
  obtain ⟨t,a,g⟩ := C.chip (f:=D.block s.2.val) k
  have e : C.area t = C.area s.2 := congrArg C.size a
  refine ⟨(b,t),C.unique (by rw [C.region,C.region]; exact a) ?_,
    C.unique (by rw [C.region,C.region];exact a) ?_,mt (C.outer_iff _).mp ?_⟩
  · rw [C.vertex_rank,C.turn_rank]
    simpa only [e,g] using u
  · rw [C.turn_rank,C.vertex_rank]
    simpa only [e,g] using v
  · simpa only [e,g] using w

def partner (s : Side D.Chip) :=
  if h : C.outer s then C.border (D.seam (C.vertex s)) else (C.inner_exists s h).choose

theorem outer_partner {s : Side D.Chip} (h : C.outer s) :
    C.partner s = C.border (D.seam (C.vertex s)) := dite_eq_left h

theorem inner_partner {s : Side D.Chip} (h : ¬ C.outer s) :
    C.vertex (C.partner s) = C.vertex (turn s) ∧
    C.vertex (turn (C.partner s)) = C.vertex s ∧ ¬C.outer (C.partner s) := by
  rw [partner,dite_eq_right h]
  exact (C.inner_exists s h).choose_spec

theorem invol : Function.Involutive C.partner := by
  intro s
  by_cases e : C.outer s
  · rw [C.outer_partner e,C.outer_partner (C.border_outer _),C.border_vertex,D.twice,
      C.border_unique _ e]
  · obtain ⟨a,b,k⟩ := C.inner_partner e
    obtain ⟨d,g,_⟩ := C.inner_partner k
    exact C.edge_inj (d.trans b) (g.trans a)

theorem fixed_iff (s : Side D.Chip) : C.partner s = s ↔ ∃ w, C.border (D.border w) = s := by
  constructor
  · intro p
    by_cases h : C.outer s
    · rw [C.outer_partner h] at p
      have k := congrArg C.vertex p
      rw [C.border_vertex] at k
      obtain ⟨w,e⟩ := (D.fixed _).mp k
      exact ⟨w,by rw [e,C.border_unique _ h]⟩
    · have e := (C.inner_partner h).1
      rw [p] at e
      exact (turn_ne s (Prod.ext (C.corner_inj _ (congrArg D.start e.symm)) rfl)).elim
  · rintro ⟨w,rfl⟩
    rw [C.outer_partner (C.border_outer _),C.border_vertex,(D.fixed _).mpr ⟨w,rfl⟩]

theorem ends (s : Side D.Chip) (h : C.partner s ≠ s) :
    D.start (C.vertex (C.partner s)) = D.start (C.vertex (turn s)) := by
  by_cases k : C.outer s
  · rw [C.outer_partner k,C.border_vertex,show C.vertex (turn s) = _ from k]
    exact D.pair _ (fun e => h (by rw [C.outer_partner k,e,C.border_unique _ k]))
  · exact congrArg _ (C.inner_partner k).1

theorem small (z : Z) : Few (fun s => C.vertex s = z) 3 := by
  have all : Few (fun _ : Fin 3 => True) 3 := by simpa using Few.total (fun _ : Fin 3 => True)
  let b := seat (C.size (D.block z)) (C.rank z)
  have gap (s : Side D.Chip) (e : C.vertex s = z) : C.num s.2 ≤ b ∧ b ≤ C.num s.2+2 := by
    dsimp [b]
    rw [← e,C.region,C.vertex_rank]
    exact near (C.good s.2) s.1
  apply all.inject (fun s => ⟨(b-C.num s.2)%3,Nat.mod_lt _ (by decide)⟩) (fun _ _ => trivial)
  intro s t p q u
  have a := gap _ p
  have d := gap _ q
  have r := congrArg Fin.val u
  change (b-C.num s.2)%3 = (b-C.num t.2)%3 at r
  have e := p.trans q.symm
  have g := (C.region s).symm.trans ((congrArg D.block e).trans (C.region t))
  have m := C.chip_unique g (by omega)
  rcases s with ⟨i,s⟩
  rcases t with ⟨j,t⟩
  change s=t at m
  subst t
  exact Prod.ext (C.corner_inj _ (congrArg D.start e)) rfl

variable {P : Type} {H : Blocks Z F V (Option P)} (E : H.Cycles)

def outline (σ : Option P → Option P) (cyclic : ∀ x y, Cyclic σ x y)
    (inj : Function.Injective (H.start ∘ H.border))
    (follow : ∀ w, H.start (H.next (H.border w)) = H.start (H.border (σ w))) :
    Outline V H.Chip P where
  base := H.start ∘ E.vertex
  corners := E.corner_inj
  wall := E.border ∘ H.border
  mate := E.partner
  reverse := E.invol
  fixed := E.fixed_iff
  ends := E.ends
  succ := σ
  unique := by
    intro a b e
    apply inj
    simpa only [Function.comp_apply,E.border_vertex] using e
  follow w := by simp only [Function.comp_apply,E.border_turn,E.border_vertex,follow]
  cycle := cyclic

end VertexDecision.Cap.Blocks.Cycles
