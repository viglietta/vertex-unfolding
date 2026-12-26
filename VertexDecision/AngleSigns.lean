import VertexDecision.WholeFacing

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare

def offer : Fin 4 → Bool → Arrow × Arrow
  | 0, false => (ca,xz)
  | 0, true => (au,xz)
  | 1, _ => (ab,ua)
  | 2, false => (uv,vy)
  | 2, true => (xu,uv)
  | 3, false => (zx,yz)
  | 3, true => (yz,xyEdge)

def testValue (p q : V3) (η : ℝ) (s : Bool) : ℝ :=
  if s then (1+η^2)*(dot3 p q)^2 - sq3 p*sq3 q else -(dot3 p q)

def arrowTest (v : Socket → V3) (η : ℝ) (i : Fin 4) (b s : Bool) : ℝ :=
  testValue (vector v (offer i b).1) (vector v (offer i b).2) η s

theorem parallel_tests (v : Socket → V3) (η : ℝ) :
    Parallel v η ↔ ∀ i, ∃ b, ∀ s, 0 < arrowTest v η i b s := by
  have e (i b) : (∀ s, 0 < arrowTest v η i b s) ↔
      Nearly η (vector v (offer i b).1) (vector v (offer i b).2) := by
    simp [arrowTest,testValue,Nearly,Bool.forall_bool,sub_pos]
  simp only [e]
  constructor
  · intro a i
    rcases (by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i with rfl|rfl|rfl|rfl
    · rcases a.first with h|h
      · exact ⟨false,h⟩
      exact ⟨true,h⟩
    · exact ⟨false,a.second⟩
    · rcases a.middle with h|h
      · exact ⟨false,h⟩
      exact ⟨true,h⟩
    rcases a.last with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  intro h
  obtain ⟨i,x⟩ := h 0
  obtain ⟨j,y⟩ := h 1
  obtain ⟨k,z⟩ := h 2
  obtain ⟨l,w⟩ := h 3
  constructor
  · cases i
    · exact .inl x
    exact .inr x
  · cases j <;> exact y
  · cases k
    · exact .inl z
    exact .inr z
  cases l
  · exact .inl w
  exact .inr w

end VertexDecision.Cap.Patch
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

def signAt (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (S : A.Design sel) (h ν depth d r η : ℝ)
    (c : Ordinary A.WallIndex sel) (i : Fin (A.sizeGrid sel))
    (j : Fin 4) (b s : Bool) :=
  arrowTest (D.shapeAt X pos δ S h ν depth d r (fun _ => i) c) η j b s

def AngleSigns (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (S : A.Design sel) (h ν depth d r η : ℝ) :=
  ∀ c i j, ∃ b, ∀ s, 0 < D.signAt X pos δ S h ν depth d r η c i j b s

theorem angles_iff :
    D.AngleSigns X pos δ S h ν depth d r η ↔ D.AllEdges X pos δ S h ν depth d r η := by
  constructor
  · intro a τ c
    have m : D.facePlan X pos δ S h ν d r τ c =
        D.facePlan X pos δ S h ν d r (fun _ => τ c) c := rfl
    rw [shapeAt,m]
    exact (parallel_tests _ _).mpr (a _ (τ c))
  intro a c i
  exact (parallel_tests _ _).mp (a (fun _ => i) c)

theorem Built.angleSigns (g : D.Built X pos δ w ε)
    (plan : (Ordinary A.WallIndex sel → Bool) → A.Design sel)
    (ok : ∀ o, (plan o).center = x ∧ (plan o).order = o ∧ D.Prepared X pos (plan o))
    (p : 0 < η) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∃ o,
      ∀ᶠ depth : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
        D.AngleSigns X pos δ (plan o) h ν depth d r η := by
  filter_upwards [g.prepare_parallel plan ok p] with h a
  filter_upwards [a] with ν b
  obtain ⟨o,t⟩ := b
  refine ⟨o,?_⟩
  filter_upwards [g.edges (S := plan o) (h := h) (ν := ν) (η := η) t] with depth e
  filter_upwards [e] with d j
  exact j.mono fun _ z => angles_iff.mpr z

theorem AngleSigns.facing [Fintype U] [Fintype K] (k : D.AngleSigns X pos δ S h ν depth d r η)
    (p : 0 < η) (τ : A.Lift sel) (C : Cladding A.WallIndex sel)
    (e : D.Deck X pos δ S h ν depth d r τ C) :
    Facing A sel S.order (D.platform X pos δ S h ν d r) C η :=
  e.facing (angles_iff.mp k) p

theorem AngleSigns.keep
    {h' ν' depth' d' r' : ℝ} (k : D.AngleSigns X pos δ S h ν depth d r η)
    (o : ∀ c i j b s, 0 < D.signAt X pos δ S h ν depth d r η c i j b s →
      0 < D.signAt X pos δ S h' ν' depth' d' r' η c i j b s) :
    D.AngleSigns X pos δ S h' ν' depth' d' r' η := by
  intro c i j
  obtain ⟨b,t⟩ := k c i j
  exact ⟨b,fun s => o c i j b s (t s)⟩

end VertexDecision.Cap.Pins.Parameters
