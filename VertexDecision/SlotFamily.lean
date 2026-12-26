import VertexDecision.WallBatch
import VertexDecision.SlotStrict

noncomputable section
namespace VertexDecision.Cap
open Flare Plane Cell Filter _root_.Topology
open scoped Classical

namespace WallLine

def PairQ (a : V2) := ScalarQ a.1 ∧ ScalarQ a.2

theorem pair_add {a b : V2} (h : PairQ a) (k : PairQ b) : PairQ (a+b) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

theorem pair_sub {a b : V2} (h : PairQ a) (k : PairQ b) : PairQ (a-b) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩

theorem pair_mul {a : V2} {t : ℝ} (h : ScalarQ t) (k : PairQ a) : PairQ (t • a) :=
  ⟨h.mul k.1,h.mul k.2⟩

theorem tick_exact {α h : ℝ} (u : ScalarQ α) (v : ScalarQ h) (b i : Bool) :
    ScalarQ (tick b i α h) := by
  cases b <;> cases i
  · exact u.mul v
  · simpa only [tick,ite_true,Bool.false_eq_true,ite_false,sq] using (u.mul v).add ((u.mul v).mul (u.mul v))
  · simpa only [tick,ite_true,Bool.false_eq_true,ite_false,sq] using ScalarQ.one.sub ((u.mul v).add ((u.mul v).mul (u.mul v)))
  · exact .sub .one (u.mul v)

theorem slot_exact {α h r : ℝ} (u : ScalarQ α) (v : ScalarQ h) (w : ScalarQ r) (b i : Bool) :
    PairQ (slotPoint b i α h r) := by
  have t := tick_exact u v b i
  exact ⟨t,v.neg.mul (.add .one ((w.mul t).mul (.sub .one t)))⟩

theorem fitted_exact {p q a t : V2} {H u : ℝ} (hp : PairQ p) (hq : PairQ q)
    (ha : PairQ a) (hH : ScalarQ H) (hu : ScalarQ u) (k : PairQ t) :
    PairQ ((fitted p q a H u).plan t) := by
  have x := pair_sub hq hp
  have y := pair_sub ha hp
  have rate : ScalarQ (fitted p q a H u).rate :=
    ((x.1.mul y.2).sub (x.2.mul y.1)).div
      (((x.1.mul x.1).add (x.2.mul x.2)).mul (hH.sub hu))
  have speed : PairQ (fitted p q a H u).speed := pair_mul rate ⟨x.2.neg,x.1⟩
  exact pair_add (pair_add hp (pair_mul k.1 x)) (pair_mul k.2 speed)

theorem fitted_cont {p q a : ℝ → V2} {u : ℝ → ℝ} {H : ℝ}
    (hp : ContinuousAt p 0) (hq : ContinuousAt q 0) (ha : ContinuousAt a 0) (hu : ContinuousAt u 0)
    (g : (fitted (p 0) (q 0) (a 0) H (u 0)).Good) (z : u 0 < H) (t : V2) :
    ContinuousAt (fun d => (fitted (p d) (q d) (a d) H (u d)).plan t) 0 := by
  let top (d : ℝ) := Cell.turn (p d) (q d) (a d)
  let bot (d : ℝ) := sq2 (q d - p d) * (H-u d)
  have topC : ContinuousAt top 0 := by unfold top Cell.turn det; fun_prop
  have botC : ContinuousAt bot 0 := by unfold bot sq2 dot2; fun_prop
  have nz : bot 0 ≠ 0 := (mul_pos g.span_pos (sub_pos.mpr z)).ne'
  let R (d : ℝ) := top d / bot d
  have rate : ContinuousAt R 0 := topC.div botC nz
  change ContinuousAt (fun d => p d + t.1 • (q d - p d) +
    t.2 • (R d • (-(q d - p d).2,(q d - p d).1))) 0
  fun_prop

end WallLine

namespace Pins.Parameters
open Plates WallLine Outline

variable {U K R : Type} {A : Pins U K R} {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {δ : ℝ → ℝ} {w : U → ℝ}
variable {ε h r d : ℝ}
variable [Fintype R] (g : D.Built X pos δ w ε)
include g

theorem Built.continuous_slot (h r : ℝ) (b : Bool) (p : A.WallIndex) (i : Bool) :
    ContinuousAt (fun d => D.lifted X pos h r d b p i) 0 := by
  let j := host A.plates.special b p
  let y := A.plates.mark j
  let v := A.plates.ground y
  exact fitted_cont (g.continuous y) (g.continuous (A.plates.march y))
    (g.family.chart v) (g.family.spatial v).snd.snd ((g.rising g.limit).1.positive j)
    (show (pos 0 v).2.2 < D.H by linarith [g.limit.tall v]) (slotPoint b i (D.rate j) h r)

theorem Built.rational_slot (qh : ScalarQ h) (qr : ScalarQ r) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ScalarQ d → ∀ b p i, PairQ (D.lifted X pos h r d b p i) := by
  filter_upwards [g.ready] with d u qd b p i
  obtain ⟨x,y⟩ := u.2.2 qd
  let j := host A.plates.special b p
  let v := A.plates.mark j
  exact fitted_exact (y v) (y (A.plates.march v)) (x.2 _).2 g.exact.height
    (x.2 _).1.2.2 (slot_exact (g.exact.rate j) qh qr b i)

theorem Built.outward (small : ∀ j, Small (D.rate j) h r) (k : D.Aligned X pos ε d) :
    A.plan.Spread A.plates.special (D.low X pos d) (D.lifted X pos h r d) ∧
    ∀ b p i, let j := host A.plates.special b p
    Cell.turn (A.plan.atLow (D.low X pos d) (A.plan.wall j))
      (A.plan.atLow (D.low X pos d) (turn (A.plan.wall j)))
      (D.lifted X pos h r d b p i) < 0 :=
  ⟨(g.rising k).1.narrow _ small,(g.rising k).1.exterior _ small⟩

theorem Built.strict (small : ∀ j, Small (D.rate j) h r) (k : D.Aligned X pos ε d)
    (p : 0 < r) (j : Option A.WallIndex) :
    let C := D.frame X pos d j
    let foot := fun u => C.chart (A.planFoot (X d) u) (A.planZ (pos d) u)
    Chain (foot j) (foot (A.plan.succ j)) (D.rate j) h r := by
  have t := (g.rising k).1
  exact (t.mount j).chain (t.inward j) (t.out j) (small j) p

theorem Built.generic {J : Type} [Finite J] (seen : J → ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      Function.Injective (fun p : Bool × A.WallIndex × Bool =>
        (D.lifted X pos h 0 0 p.1 p.2.1 p.2.2).1) ∧
      (∀ b p i j, (D.lifted X pos h 0 0 b p i).1 ≠ seen j) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → ∀ j, Small (D.rate j) h r := by
  filter_upwards [g.shift.separate,g.shift.avoid seen,g.small] with h sep avoid small
  refine ⟨?_,fun b p i => avoid (host A.plates.special b p) b i,small⟩
  rintro ⟨b,p,i⟩ ⟨c,q,j⟩ e
  have eq := sep (a₁ := (host A.plates.special b p,b,i)) (a₂ := (host A.plates.special c q,c,j)) e
  obtain ⟨k,t⟩ := Prod.mk.inj eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
  have u : p=q := by
    by_cases m : b = true ∧ p = A.plates.special <;>
      by_cases n : b = true ∧ q = A.plates.special <;>
      simp [host,m,n] at k <;> grind
  rw [u]

end Pins.Parameters
end VertexDecision.Cap
