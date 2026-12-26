import VertexDecision.AllEdges
import VertexDecision.Facing
import VertexDecision.DeckInstall

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open VertexDecision.Transverse DiskSection Branches
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

variable {x : A.Tile → V2} {η : ℝ}

theorem intact_copy {order : Ordinary A.WallIndex sel → Bool} {v : Apex A}
    {C : Cladding A.WallIndex sel} (k : A.plan.Decked A.plates.special sel order v C)
    (p : 0 < η) (i : Join j A.WallIndex) :
    let t := A.plan.roof A.plates.special (chosen sel i)
    CopyAt η (A.plan.roofFace A.plates.special sel order v C (.inl i))
      (v (.inr t.a)) (v (.inr t.b)) := by
  let t := A.plan.roof A.plates.special (chosen sel i)
  obtain ⟨l,_,a,b,c⟩ := interpolate (v (.inr t.a)) (v (.inr t.b)) (v t.c)
    (k.sign (chosen sel i) false) 0 1 0
  have flat := k.flat (.inl i)
  dsimp only
  rw [intact_as_image] at flat ⊢
  refine exact_copy ?_ flat ⟨.inr t.a,.inl rfl,rfl⟩ ⟨.inr t.b,.inr (.inl rfl),rfl⟩
    l (by rw [a,b]; norm_num) ?_ p.le
  · apply (Set.finite_range v).subset
    rintro _ ⟨j,_,rfl⟩
    exact ⟨j,rfl⟩
  rintro _ ⟨j,e,rfl⟩
  rw [a,b]
  change j = .inr t.a ∨ j = .inr t.b ∨ j = t.c at e
  rcases e with rfl|rfl|rfl <;> simp [a,b,c]

variable [Fintype K] [Fintype U] {C : Cladding A.WallIndex sel} {τ : A.Lift sel}

theorem Deck.patch_eq (k : D.Deck X pos δ S h ν depth d r τ C) (c) :
    C.loc c = D.shapeAt X pos δ S h ν depth d r τ c := by
  funext i
  rcases i with j|⟨m,l⟩
  · rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) j with rfl|rfl|rfl
    · exact k.decked.first c
    · exact k.decked.second c
    exact k.decked.last c
  exact k.rim _ _ _

theorem Deck.facing (k : D.Deck X pos δ S h ν depth d r τ C)
    (a : D.AllEdges X pos δ S h ν depth d r η) (p : 0 < η) :
    Facing A sel S.order (D.platform X pos δ S h ν d r) C η := by
  refine ⟨intact_copy k.decked p,?_⟩
  intro c m
  have h := a τ c
  rw [← k.patch_eq c] at h
  obtain ⟨which,g⟩ := (C.frame c).rows (C.cuts c) (C.rates c) (C.depth c)
    (k.decked.short c) (k.decked.good c) p h
  exact ⟨which m,g m⟩

theorem Built.facing (g : D.Built X pos δ w ε)
    (plan : (Ordinary A.WallIndex sel → Bool) → A.Design sel)
    (ok : ∀ o, (plan o).center = x ∧ (plan o).order = o ∧ D.Prepared X pos (plan o))
    (p : 0 < η) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∃ o,
      ∀ᶠ depth : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ τ C, D.Deck X pos δ (plan o) h ν depth d r τ C →
        Facing A sel (plan o).order (D.platform X pos δ (plan o) h ν d r) C η := by
  filter_upwards [g.prepare_parallel plan ok p] with h a
  filter_upwards [a] with ν b
  obtain ⟨o,t⟩ := b
  refine ⟨o,?_⟩
  filter_upwards [g.edges (S := plan o) (h := h) (ν := ν) (η := η) t] with depth e
  filter_upwards [e] with d j
  filter_upwards [j] with r n τ C k
  exact k.facing n p

end VertexDecision.Cap.Pins.Parameters
