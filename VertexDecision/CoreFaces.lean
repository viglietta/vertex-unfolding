import VertexDecision.CoreGround

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare
open scoped Classical

variable {V T P U B : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) [Fintype P] [Fintype T]
variable (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))

def topIndex : Piece P sel → CoreF U P sel
  | .inl (.inl e) => .inr (some (along (interior e)))
  | .inl (.inr p) => .inr (some (along (first p)))
  | .inr (k,c) => .inr (some (Patch.tag k c))

omit [Fintype P] [Fintype T] in
theorem core_cases (f : CoreF U P sel) :
    (∃ a, f = .inl a) ∨ (∃ j, f = .inr (wallIndex special sel j)) ∨
      ∃ z, f = topIndex sel z := by
  rcases f with a|e
  · exact .inl ⟨_,rfl⟩
  right
  rcases e with _|(((i|p)|p)|(i|j|k))|(i|j)
  · exact .inl ⟨some special,by simp [wallIndex,exchange]⟩
  · exact .inr ⟨.inl (.inl i),rfl⟩
  · exact .inr ⟨.inl (.inr p),rfl⟩
  · exact .inl ⟨exchange special (some p),by simp [wallIndex,exchange_twice]; rfl⟩
  · exact .inr ⟨.inr (0,i),rfl⟩
  · exact .inr ⟨.inr (1,j),rfl⟩
  · exact .inr ⟨.inr (2,k),rfl⟩
  · exact .inr ⟨.inr (3,i),rfl⟩
  · exact .inr ⟨.inr (4,j),rfl⟩

omit [Fintype P] [Fintype T] in
theorem decode_tip (z : Piece P sel) :
    (shellEquiv special sel).symm (Sum.inl (topIndex (U := U) sel z)) =
      Sum.inl (Sum.inl z) := by
  apply (shellEquiv special sel).injective
  rw [Equiv.apply_symm_apply]
  rcases z with (e|p)|k <;> rfl

theorem uses_top (z : Piece P sel) (x : Vertex V P sel) :
    L.coreUses special sel order C count (topIndex sel z) (.inl x) ↔
      L.holds special sel order z x := by
  unfold coreUses shellUses
  rw [decode_tip]
  rfl

theorem never_ground (z : Piece P sel) (x : B) :
    ¬L.coreUses special sel order C count (topIndex sel z) (.inr x) := by
  unfold coreUses shellUses
  rw [decode_tip]
  exact id

theorem roof_eq (v : Corner V T P → V3) (c : Cladding P sel) (x : B → V3) (z : Piece P sel) :
    L.coreFace special sel order C count (Sum.elim (topPos v c) x) (topIndex sel z) =
      L.roofFace special sel order v c z := by
  funext p
  apply propext
  constructor
  · rintro ⟨i|i,h,rfl⟩
    · exact ⟨i,(L.uses_top special sel order C count z i).mp h,rfl⟩
    exact (L.never_ground special sel order C count z i h).elim
  · rintro ⟨i,h,rfl⟩
    exact ⟨.inl i,(L.uses_top special sel order C count z i).mpr h,rfl⟩

theorem covered_core (low : Function.Surjective (L.base ∘ L.wall))
    (all : Function.Surjective C.floor) (x : CoreV V P B sel) :
    ∃ f, L.coreUses special sel order C count f x := by
  rcases x with (x|⟨i,d⟩)|b
  · obtain ⟨j,rfl⟩ := low x
    exact ⟨_,(L.uses_wall special sel order C count j _).mpr (.inl rfl)⟩
  · obtain ⟨k,n⟩ := exists_ne i
    obtain ⟨f,h,_⟩ := L.core_border special sel order C count d i k n.symm
    exact ⟨f,h.1⟩
  · obtain ⟨j,rfl⟩ := all b
    exact ⟨_,(L.uses_ground special sel order C count j _).mpr (.inl rfl)⟩

end VertexDecision.Cap.Outline

namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Slice Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}
open Flare.Sections (Form)
set_option synthInstance.maxSize 16384

variable {v : Apex A} {T : A.Tile} {sel : Nonroot T → Fin 3}
variable {order : Ordinary A.WallIndex sel → Bool} {C : Cladding A.WallIndex sel}
variable [Fintype K] [Fintype U]

variable {hub : Side A.Tile → V2} {N : Bool × A.WallIndex → V2} {Z : ℝ}

variable (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d)
variable (u : A.Upright (X d) (pos d) (δ d) w)
variable (m : D.Attached X pos δ h r d v)
variable (s : ∀ j, Small (D.rate j) h r) (pr : 0 < r)
variable (cl : A.Cluster (D.yard X pos h r d))
variable (z : Levels v C D.H Z) (deck : A.plan.Decked A.plates.special sel order v C)
variable (o : A.plan.Overlay A.plates.special (D.low X pos d) hub (D.lifted X pos h r d) N (δ d) v)
variable (test : ∀ j, A.plan.WallTest A.plates.special sel v j ((D.frame X pos d j).level (δ d)))
local notation "F" => D.frame X pos d
local notation "W" => faceWall order (pos d) v C
local notation "Q" => A.plan.roofFace A.plates.special sel order v C
local notation "J" => joined order (pos d) v C
local notation "P" => assign (pos d) v C
local notation "Y" => D.yard X pos h r d

set_option maxHeartbeats 800000

theorem top_eq (f : Piece A.WallIndex sel) : J (topIndex sel f) = Q f :=
  A.plan.roof_eq _ _ _ _ _ _ _ _ _

omit [Fintype K] [Fintype U] in
theorem base_onto : Function.Surjective A.foundation.floor :=
  A.plates.floor_onto A.plan A.ordered A.visible

include g k u m s pr cl z deck o test in
theorem Attached.proper (a b : CoreF U A.WallIndex sel) : Joint (J a) (J b) := by
  have top (f h : Piece A.WallIndex sel) : Joint (Q f) (Q h) := deck.proper f h
  rcases core_cases A.plates.special sel a with ⟨a,rfl⟩|⟨j,rfl⟩|⟨f,rfl⟩ <;>
    rcases core_cases A.plates.special sel b with ⟨b,rfl⟩|⟨l,rfl⟩|⟨t,rfl⟩ <;>
    (try simp only [plate,top_eq])
  · exact plate_plate u a b
  · exact (m.wall_plate g k u cl l a).symm
  · exact ground_roof k z deck a t
  · exact m.wall_plate g k u cl j b
  · exact m.wall_wall g k u cl j l
  · exact m.wall_roof g k u s pr cl z deck o test j t
  · exact (ground_roof k z deck b f).symm
  · exact (m.wall_roof g k u s pr cl z deck o test l f).symm
  · exact top f t

include g k u m deck in
theorem Attached.planar (f : CoreF U A.WallIndex sel) :
    Separation.FlatFace {x | J f x} := by
  rcases core_cases A.plates.special sel f with ⟨a,rfl⟩|⟨j,rfl⟩|⟨b,rfl⟩
  · rw [plate]
    exact u.flat _
  · exact m.flat g k u j
  · rw [top_eq]
    exact deck.flat b

end VertexDecision.Cap.Pins.Parameters
