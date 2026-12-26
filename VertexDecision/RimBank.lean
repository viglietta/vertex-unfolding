import VertexDecision.PeakWall
import VertexDecision.Blueprint

noncomputable section
namespace VertexDecision.Cap
open Flare Separation

namespace Patch

structure Pattern where
  side : Depth
  toward : Depth
  cuts : Cuts
  rates : Rates

def Pattern.apex (p : Pattern) (a b c : V3) (z : ℝ) : V3 :=
  let x := mix (mix a b p.side.val) c p.toward.val
  (x.1,x.2.1,z)

def Pattern.build (p : Pattern) (a b c : V3) (z : ℝ) (mixed : Bool) : Blueprint :=
  ⟨a,b,c,p.apex a b c z,mixed,p.cuts⟩

end Patch

namespace Pins
open Plates Outline Patch
open scoped Classical

variable {U K R : Type} (A : Pins U K R)

structure Design {j : A.Tile} (sel : Nonroot j → Fin 3) where
  center : A.Tile → V2
  order : Ordinary A.WallIndex sel → Bool
  patch : Ordinary A.WallIndex sel → Patch.Pattern

abbrev Bank {j : A.Tile} (sel : Nonroot j → Fin 3) :=
  Old A.Tile A.WallIndex ⊕ Row × Ordinary A.WallIndex sel

variable {A} {j : A.Tile} {sel : Nonroot j → Fin 3} [Fintype R]

def sizeGrid (A : Pins U K R) {j : A.Tile} (sel : Nonroot j → Fin 3) :=
  3*Fintype.card (Ordinary A.WallIndex sel) + Fintype.card (Join j A.WallIndex) + 1

abbrev Lift (A : Pins U K R) {j : A.Tile} (sel : Nonroot j → Fin 3) :=
  Ordinary A.WallIndex sel → Fin (A.sizeGrid sel)

def originLift : A.Lift sel := fun _ => ⟨0,Nat.succ_pos _⟩

def nudgeHeight {n : ℕ} (i : Fin n) (r : ℝ) := r * (i.val+1 : ℝ)/(n+1)

def wedgePoint (a b u : V2) (ν : ℝ) := (1-ν) • ((2:ℝ)⁻¹ • (a+b)) + ν • u

namespace Parameters

variable (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3) (δ : ℝ → ℝ)
variable (S : A.Design sel) (h ν depth d r : ℝ) (τ : A.Lift sel)

def centers := A.plan.mini (D.low X pos d) S.center ν

def dips (a : Bool × A.WallIndex) :=
  let m := D.lifted X pos h r d a.1 a.2
  wedgePoint (m false) (m true)
    (A.plan.wallHub A.plates.special (D.centers X pos S ν d) a.1 a.2) ν

def platform : Apex A :=
  D.peakPos X pos δ h r d (D.centers X pos S ν d) (D.dips X pos S h ν d r)

def facePlan (c : Ordinary A.WallIndex sel) : Blueprint :=
  let v := D.platform X pos δ S h ν d r
  let a := A.plan.arranged A.plates.special sel S.order c
  (S.patch c).build (v (.inr a.a)) (v (.inr a.b)) (v a.c)
    (D.upperLine h r + nudgeHeight (τ c) r) a.c.isLeft

def realPoint : A.Bank sel → Fin 3 → V3
  | .inl a, i => D.platform X pos δ S h ν d r (.inr (i,a))
  | .inr (m,c), i => (D.facePlan X pos δ S h ν d r τ c).rim (S.patch c).rates depth r m i

def reference (e : A.Bank sel) (i : Fin 3) :=
  xy (D.realPoint X pos (fun _ => 1) S h ν depth d 0 originLift e i)

def focus (e : A.Bank sel) := D.reference X pos S 0 0 0 0 e 0

end Parameters
end Pins
end VertexDecision.Cap
