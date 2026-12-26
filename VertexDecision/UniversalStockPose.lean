import VertexDecision.UniversalStockTree

noncomputable section
namespace VertexDecision.Universal.Stock.Built
open Flare Tilt Ten Connector Branches
open VertexMachine.UniversalRun Trace.Build

variable {m : ℕ} {L : ℚ} {a : ℕ → Turn} {p q : Piece m}

theorem place {f : V2 → V2} (h : ∀ x y, sq2 (f x - f y) = sq2 (x-y)) :
    ∃ P : World.Pose, P.view = f := by
  obtain ⟨u,v,b,d⟩ := Lock.orientation (S:=Set.univ) (f:=f) (a:=(1,0)) (b:=(0,1))
    (fun x _ y _ => h x y) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (by norm_num [Lock.det])
  exact ⟨⟨f 0,u,v,b⟩,funext fun x => (d x (Set.mem_univ x)).symm⟩

theorem turn (s : Fit L m a) (P : World.Pose) :
    ∃ X : Piece m → World.Pose, positions L m X ∧ ∀ b, X (.inl b) = P := by
  have move (b : Arm m) : ∃ Q : World.Pose, Q.view = P.view ∘ draw L m a (.inr b) := by
    apply place
    intro x y
    simp only [Function.comp_apply,rigid,iso]
  choose W w using move
  let X : Piece m → World.Pose := Sum.elim (fun _ => P) W
  have u (p : Piece m) : (X p).view = P.view ∘ draw L m a p := by
    rcases p with b|b
    · rfl
    exact w b
  refine ⟨X,⟨?_,?_⟩,fun _ => rfl⟩
  · intro p q e
    have r (p : Piece m) : convexHull ℝ ((X p).view '' shown L m p) = P.view '' region L m a p := by
      rw [u,Set.image_comp,StrictTree.move_hull (rigid P)]
      rfl
    rw [r,r,Set.disjoint_iff_inter_eq_empty,← interior_inter,
      ← Set.image_inter (StrictTree.move_injective (rigid P))]
    rcases clean s e with h|⟨i,_,h⟩
    · rw [Set.disjoint_iff_inter_eq_empty.mp h,Set.image_empty,interior_empty]
    rw [h,Set.image_singleton,interior_singleton]
  intro e
  rw [u,u,Function.comp_apply,Function.comp_apply,pin s]

theorem pack (big : (40000:ℚ) ≤ L) (m : ℕ) (M : Motion) :
    ∃ X : Piece m → World.Pose, positions L m X ∧ ∀ b, World.matrix (X (.inl b)) = array M := by
  obtain ⟨a,s⟩ := fits big m
  obtain ⟨X,h,e⟩ := turn s ⟨M.shift,M.u,M.v,M.basis⟩
  refine ⟨X,h,fun b => ?_⟩
  rw [e]
  funext i j
  cases j <;> rfl

theorem assemble (big : (40000:ℚ) ≤ L) {d : Data} {M : Fin d.n → Motion}
    (h : d.D.rigid M) : d.linked L M := by
  refine ⟨h.1,fun w e => ?_⟩
  obtain ⟨X,k,f⟩ := pack big d.height (M w.1)
  obtain ⟨u,v⟩ := h.2 w e
  refine ⟨X,k,f false,?_⟩
  rw [f true]
  funext i j
  unfold VertexDecision.Universal.array
  rw [u,v]

end VertexDecision.Universal.Stock.Built
