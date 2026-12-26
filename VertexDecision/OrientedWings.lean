import VertexDecision.OrientedPlateLayout
import VertexDecision.OrientedMount
import VertexDecision.WallStart

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Branches

def DirectChart (C : Frame) (d : ℝ) (f : V3 → V2) :=
  ∃ k : ℝ, 0 < k ∧ ∀ x y z,
    Cell.turn (f (C.position d x)) (f (C.position d y)) (f (C.position d z)) =
      k * Cell.turn x y z

theorem DirectChart.positive {C : Frame} {d : ℝ} {f : V3 → V2}
    (h : DirectChart C d f) {x y z : V2} (s : 0 < Cell.turn x y z) :
    0 < Cell.turn (f (C.position d x)) (f (C.position d y)) (f (C.position d z)) := by
  obtain ⟨k,p,w⟩ := h
  rw [w]
  exact mul_pos p s

theorem spread_turn (b : Bool) (o x y z : V2) :
    Cell.turn (spread b o x) (spread b o y) (spread b o z) = -Cell.turn x y z := by
  have u : 0 < Real.sqrt 2 := by positivity
  have v : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  cases b <;> norm_num [spread,polarity,Cell.turn,Plane.det] <;>
    field_simp <;> rw [v] <;> ring

theorem Strip.map_turn (F : Strip) (x y z : V2) :
    Cell.turn (F.map x) (F.map y) (F.map z) = (F.width*F.depth)*Cell.turn x y z := by
  simp only [Strip.map,Cell.turn,Plane.det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem flip_turn (x y z : V2) :
    Cell.turn (flipPoint x) (flipPoint y) (flipPoint z) = -Cell.turn x y z := by
  simp only [flipPoint,Cell.turn,Plane.det,Prod.fst_sub,Prod.snd_sub]
  ring

variable {F : Strip} {C : Frame} {d α h r ε B : ℝ} {a x : V2} {S : V3 → Prop}

theorem Safe.oriented_wing (g : Safe C d α h r ε) (w : C.length ≤ 1) (k : h ≤ 1/2)
    (l : Rail a α) (b : 1 ≤ B) (z : 4*(B+1) ≤ a.2)
    (i : Bool) (o : V2) (foot : S (C.position d a)) (tip : S (atEnd C d α h r i))
    (profile : ∀ v, S v → v = C.position d a ∨ ∃ x, Lip α h r x ∧ C.position d x = v) :
    ∃ f, Wing S (C.position d a) (atEnd C d α h r i) i o B f ∧ DirectChart C d (flipPoint ∘ f) := by
  obtain ⟨F,G,c,u⟩ := g.copy
  let f (x : V3) := spread i o (G x-F.map a)
  have range (v : V3) (m : S v) : v ∈ Set.range (C.position d) := by
    rcases profile v m with rfl|⟨x,_,rfl⟩
    · exact ⟨a,rfl⟩
    · exact ⟨x,rfl⟩
  have h₀ : f (C.position d a) = o := by simp [f,c.take,spread_zero]
  have field (v : V3) (m : S v) : (f v).1 ≤ o.1 ∧ 0 ≤ side i o (f v) := by
    rcases profile v m with rfl|⟨x,p,rfl⟩
    · rw [h₀]; simp [side]
    have t := far u (c.width.trans w) k g.near l b z p i o
    rw [show f (C.position d x) = spread i o (F.map x-F.map a) by simp only [f,c.take]]
    exact ⟨t.1,(by linarith : 0 ≤ B).trans t.2⟩
  refine ⟨f,⟨?_,foot,tip,h₀,fun v t => (field v t).1,fun v t => (field v t).2,?_,?_⟩,?_⟩
  · intro x y hx hy
    unfold f
    rw [spread_distance,sub_sub_sub_cancel_right]
    exact c.metric range x y hx hy
  · have p : Lip α h r (slotPoint i i α h r) :=
      .inr (.inr ⟨_,g.small.shifts i i,rfl⟩)
    simp only [f,atEnd,c.take]
    exact (far u (c.width.trans w) k g.near l b z p i o).2
  · intro v m
    obtain ⟨x,n,rfl⟩ : ∃ x, Profile α h r x ∧ C.position d x = v := by
      rcases profile v m with rfl|⟨x,p,rfl⟩
      · exact ⟨a,.inl l,rfl⟩
      · exact ⟨x,.inr p,rfl⟩
    simp only [f,spread_side,atEnd,c.take]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have j := u.support i (by linarith [g.near] : 8*ε ≤ 1) le_rfl n
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at j ⊢
    linarith
  · refine ⟨F.width*F.depth,mul_pos F.pos (zero_lt_one.trans_le F.high),?_⟩
    intro x y z
    simp only [f,Function.comp_apply,c.take,flip_turn,spread_turn,neg_neg]
    simp only [Cell.turn,sub_sub_sub_cancel_right]
    exact F.map_turn x y z

end VertexDecision.Cap.WallLine
end

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Patch Plane Plates WallLine Outline Filter _root_.Topology DiskSection Branches
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}

set_option synthInstance.maxSize 16384

variable {v : Apex A} {T : A.Tile} {sel : Nonroot T → Fin 3}
variable {order : Ordinary A.WallIndex sel → Bool} {C : Cladding A.WallIndex sel}
variable [Fintype K] [Fintype U]


variable {which : Ordinary A.WallIndex sel → Row → Bool → Bool}

variable (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
    (m : D.Attached X pos δ h r d v)
    (safe : ∀ j, WallLine.Safe (D.frame X pos d j) (δ d) (D.rate j) h r ε)
include g k u m safe

theorem Attached.oriented_wing {B : ℝ} (b : 1 ≤ B) (l : h ≤ 1/2)
    (tall : 4*(B+1) ≤ D.H - (pos d (A.point A.root)).2.2)
    (i : Bool) (o : V2) :
    ∃ f, Wing (Branches.initial (joined order (pos d) v C) (splitEdge A.plates.special sel) (.inr i))
      (pos d (A.point A.root))
      (armPin order C which (pos d) v (splitEdge A.plates.special sel,i)) i o B f ∧
      DirectChart (D.frame X pos d (host A.plates.special i A.plates.special)) (δ d) (flipPoint ∘ f) := by
  rw [split_face,splitEdge,m.peg]
  let j := host A.plates.special i A.plates.special
  have e : pair A j := by cases i <;> simp [pair,j,host]
  have top : faceWall order (pos d) v C j (D.post X pos δ h r d j i i) :=
    (m.actual _ _).mpr (.inr (.inr (.inr (.inr ⟨i,A.plates.special,i,rfl,rfl⟩))))
  obtain ⟨y,z,foot,p⟩ := m.special (order := order) (C := C) g k u j e (safe j).small
  have height : 4*(B+1) ≤ (D.floorPoint X pos d j j).2 := by
    change 4*(B+1) ≤ D.H - (pos d (A.foundation.floor j)).2.2
    rwa [(fixed e).1]
  rw [← y] at foot ⊢
  refine (safe j).oriented_wing (k.short (safe j).near g.positive e) l z b height i o foot top ?_
  intro x hx
  obtain ⟨v,rfl|t,q⟩ := p x hx
  · exact .inl q.symm
  · exact .inr ⟨v,t,q⟩

end VertexDecision.Cap.Pins.Parameters
