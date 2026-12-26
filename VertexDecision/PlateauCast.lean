import VertexDecision.Plateau

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology

open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

variable {x : A.Tile → V2} {η : ℝ}

variable {n m : ℕ} {τ : A.Lift sel}

variable {s : Seeds} {h' ν' depth' d' r' : ℝ}


open Patch.Select

abbrev HeaderAt (A : Pins U K R) := Header (Belt R) A.Tile A.WallIndex

structure Configuration (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (h ν d r : ℝ) (m : HeaderAt A) : Prop where
  origin : ∀ v, cast2 (m.origin v) = D.low X pos d v
  wall : ∀ b p, let j := host A.plates.special b p
    (m.wall b p).Rel (D.frame X pos d j) (D.rate j)
  key : ∀ b p, m.key b p = A.plan.wall (host A.plates.special b p)
  height : (m.H:ℝ) = D.H
  hstep : (m.h:ℝ) = h
  opening : (m.ν:ℝ) = ν
  compression : (m.δ:ℝ) = δ d
  curve : (m.r:ℝ) = r

variable {q : RecipeAt A sel} {m0 : HeaderAt A} (k : D.Matches X pos q)
variable (a : D.Configuration X pos δ h ν d r m0) (n : ℕ)
include a

namespace Configuration

theorem top : (m0.top:ℝ) = D.upperLine h r := by
  simp [Header.top,a.height,a.hstep,a.curve,upperLine]

theorem mouth (b p i) :
    cast2 (m0.mouth b p i).1 = D.lifted X pos h r d b p i ∧
      (m0.H:ℝ) - ((m0.mouth b p i).2:ℝ) = D.edgeZ h r b p i := by
  have y := (a.wall b p).coords b i m0.h m0.r
  rw [a.hstep,a.curve] at y
  exact ⟨y.1,by rw [a.height,Header.mouth,y.2];rfl⟩

theorem slot (b p i) : (m0.slotZ b p i:ℝ) = D.markZ h r b p i := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · rw [Header.slotZ,Rat.cast_sub]; exact (a.mouth b p false).2
  · exact a.top
  rw [Header.slotZ,Rat.cast_sub]; exact (a.mouth b p true).2

theorem level (i : Corner (Belt R) A.Tile A.WallIndex) :
    (m0.level i:ℝ) = Sum.elim (fun _ => D.H) (D.ceiling h r) i := by
  rcases i with v|⟨i,(t|p)|p⟩
  · exact a.height
  · exact a.top
  · exact a.slot false p i
  exact a.slot true p i

include k

local notation "Y" => A.plan.mini (D.low X pos d) (cast2 ∘ q.centers n) ν

theorem center (i) : cast2 (m0.mini q n i) = Y i := by
  simp only [Header.mini,cast2_add,cast2_smul,cast2_sub,a.opening,k.base,a.origin]
  rfl

variable (o : Ordinary A.WallIndex sel → Bool) [DecidableEq (Ordinary A.WallIndex sel)]
local notation "S0" => compile q n o
local notation "M0" => D.lifted X pos h r d
local notation "N0" => D.dips X pos S0 h ν d r

theorem notch (b p) : cast2 (m0.notch q n b p) = N0 (b,p) := by
  simp only [Header.notch,cast2_add,cast2_smul,Rat.cast_sub,Rat.cast_one,Rat.cast_inv,
    Rat.cast_ofNat,a.opening,(a.mouth b p false).1,(a.mouth b p true).1,a.center k n,a.key]
  rfl

theorem slotXY (b p i) : cast2 (m0.slotXY q n b p i) = slotPlan M0 N0 b p i := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact (a.mouth b p false).1
  · exact a.notch k n o b p
  exact (a.mouth b p true).1

theorem uv (i) : cast2 (m0.uv q n i) = placeAt (D.low X pos d) Y M0 N0 i := by
  rcases i with v|⟨i,(t|p)|p⟩
  · exact a.origin v
  · exact a.center k n (i,t)
  · exact a.slotXY k n o false p i
  exact a.slotXY k n o true p i

theorem location (i) :
    GridSweep.xyz (m0.location q n i) = D.platform X pos δ S0 h ν d r i := by
  have l := a.uv k n o i
  have r := congrArg Prod.fst l
  have t := congrArg Prod.snd l
  change ((m0.uv q n i).1:ℝ) = _ at r
  change ((m0.uv q n i).2:ℝ) = _ at t
  simp only [GridSweep.xyz,Header.location,Rat.cast_mul,r,t,a.compression,a.level]
  rfl

end Configuration

include k
omit a in
theorem Configuration.switches (z : D.Configuration X pos δ h ν 0 0 m0) :
    m0.switches q n = D.autoOrder X pos (cast2 ∘ q.centers n) h ν := by
  funext c
  let o : Ordinary A.WallIndex sel → Bool := fun _ => false
  have l (i) : ((m0.uv q n i).1:ℝ) = D.oldLine X pos (cast2 ∘ q.centers n) h ν i :=
    congrArg Prod.fst (z.uv k n o i)
  unfold Header.switches
  rw [k.tri]
  exact autoOrder_rat _ _ _ _ ⟨l _,l _,l _⟩

end VertexDecision.Cap.Pins.Parameters
