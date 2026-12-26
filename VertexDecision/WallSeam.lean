import VertexDecision.TopSeams

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Patch Separation Slice
open Flare.Sections (Form)
open scoped Classical

variable {V T P : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable {order : Ordinary P sel → Bool} {v : Corner V T P → V3} {R : Cladding P sel}
variable {low : V → V2} {u : Side T → V2} {mouth : Bool → P → Bool → V2}
variable {N : Bool × P → V2} {d H Z : ℝ} {w : Option P} {l : Form}

theorem shared_slot {f : Piece P sel} {x y : Vertex V P sel}
    (ne : x ≠ y) (a : L.holds special sel order f x) (b : L.holds special sel order f y)
    (c : L.top special sel w (.inl x)) (e : L.top special sel w (.inl y)) :
    ∃ i p k, host special i p = w ∧ k ≠ 1 ∧ L.holds special sel order f (corner (Cap.S i p k)) := by
  have one {x : Vertex V P sel} (on : L.holds special sel order f x)
      (hi : L.top special sel w (.inl x)) :
      (∃ v, x = .inl v) ∨
      ∃ i p k, host special i p = w ∧ k ≠ 1 ∧ L.holds special sel order f (corner (Cap.S i p k)) := by
    rcases hi with t|t|⟨i,p,k,h,q,t⟩
    · exact .inl ⟨_,Sum.inl.inj t⟩
    · exact .inl ⟨_,Sum.inl.inj t⟩
    · exact .inr ⟨i,p,k,h,q,Sum.inl.inj t ▸ on⟩
  rcases one a c with ⟨i,rfl⟩|hit
  · rcases one b e with ⟨j,rfl⟩|hit
    · have p := L.project special sel order (f := f) (x := .inl i) a
      have q := L.project special sel order (f := f) (x := .inl j) b
      unfold uses Triangle.has at p q
      grind
    exact hit
  exact hit

theorem inner_piece (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (w : Option P) (f : Piece P sel) :
    ∃ x, L.holds special sel order f x ∧ ¬L.top special sel w (.inl x) := by
  rcases f with j|⟨k,c⟩
  · obtain ⟨i,h,p⟩ := L.inner_corner special (chosen sel j)
    refine ⟨corner i,⟨i,h,rfl⟩,fun hit => ?_⟩
    obtain ⟨b,m,e⟩ := L.top_outer special sel hit
    exact p ((retain_inj sel e) ▸ m)
  obtain ⟨m,i,z⟩ := (by decide : ∀ k : Row, ∃ m i, Sum.inr (m,i) ∈ Patch.cycle k) k
  refine ⟨fresh sel c m i,⟨.inr (m,i),z,rfl⟩,fun hit => ?_⟩
  obtain ⟨b,_,e⟩ := L.top_outer special sel hit
  exact corner_ne b m c i (Sum.inl.inj e)

theorem Decked.wall_seam (g : L.Decked special sel order v R) (z : Levels v R H Z)
    (o : L.Overlay special low u mouth N d v) (t : L.WallTest special sel v w l)
    (out : ∀ b p i, host special b p = w →
      Cell.turn (low (L.startAt w)) (low (L.endAt w)) (mouth b p i) < 0)
    {f : Piece P sel} {x y : Vertex V P sel} (ne : x ≠ y)
    (a : L.holds special sel order f x) (b : L.holds special sel order f y)
    (c : L.top special sel w (.inl x)) (e : L.top special sel w (.inl y)) :
    ∃ q, L.roofFace special sel order v R f q ∧ l.atPt q ≠ 0 := by
  obtain ⟨i,p,k,h,n,bm⟩ := shared_slot ne a b c e
  obtain ⟨m,rfl⟩ : ∃ m : Bool, k = if m then 2 else 0 := by
    exact (by decide : ∀ k : Fin 3, k ≠ 1 → ∃ m : Bool, k = if m then 2 else 0) k n
  let j : Corner V T P := Cap.S i p (if m then 2 else 0)
  have hit : Hull (L.roofFace special sel order v R f) (v j) :=
    .vertex ⟨_,bm,on_corner _ _ _⟩
  have beyond : L.beyondSide special low mouth w (recover d (v j)) := by
    change L.beyondSide special low mouth w (squeeze d⁻¹ (flatPlan v j))
    rw [o.projection,Function.comp_apply,unsqueeze o.positive]
    have eq : placeAt low u mouth N j = mouth i p m := by
      cases m <;> simp [j,Cap.S,placeAt,highAt_slot,slotPlan]
    rw [eq]
    exact ⟨out _ _ _ h,fun _ _ _ _ _ b => b _ ⟨i,p,m,h,rfl⟩⟩
  obtain ⟨q,r,s⟩ := L.inner_piece special sel order w f
  exact ⟨_,⟨_,r,rfl⟩,fun eq => s ((g.wall_hit z t o f hit beyond q r).2 eq)⟩

end VertexDecision.Cap.Outline
