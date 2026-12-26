import VertexDecision.TwinAngles

namespace VertexDecision.Cap.Pins.Parameters

def flipLong (a b c : ℚ) : Bool := decide (|a-c| < |b-c|)

end VertexDecision.Cap.Pins.Parameters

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


open VertexDecision.Transverse

def oldLine (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (x : A.Tile → V2) (h ν : ℝ) (i : Corner (Belt R) A.Tile A.WallIndex) : ℝ :=
  let low := D.low X pos 0
  let m := D.lifted X pos h 0 0
  let u := A.plan.mini low x ν
  let z := fun a : Bool × A.WallIndex => wedgePoint (m a.1 a.2 false) (m a.1 a.2 true)
    (A.plan.wallHub A.plates.special u a.1 a.2) ν
  (placeAt low u m z i).1

def autoOrder (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (x : A.Tile → V2) (h ν : ℝ) (c : Ordinary A.WallIndex sel) : Bool :=
  let t := A.plan.roof A.plates.special c.val
  let u := D.oldLine X pos x h ν
  decide (|u (.inr t.a)-u t.c| < |u (.inr t.b)-u t.c|)

theorem autoOrder_rat (c : Ordinary A.WallIndex sel) (a b z : ℚ)
    (e : let t := A.plan.roof A.plates.special c.val
         let u := D.oldLine X pos x h ν
         (a:ℝ) = u (.inr t.a) ∧ (b:ℝ) = u (.inr t.b) ∧ (z:ℝ) = u t.c) :
    flipLong a b z = D.autoOrder X pos x h ν c := by
  unfold flipLong autoOrder
  dsimp only at e ⊢
  rw [← e.1,← e.2.1,← e.2.2]
  apply decide_eq_decide.mpr
  norm_cast

theorem automatic (e : S.center = x) (f : S.order = D.autoOrder X pos x h ν)
    (a : D.DistinctOld S h ν X pos) : D.suitable X pos S h ν S.order := by
  subst x
  intro c
  let t := A.plan.roof A.plates.special c.val
  let u := D.baseline X pos S h ν
  have m : u (.inr t.a) ≠ u (.inr t.b) := a.first_pair c.val
  by_cases w : |u (.inr t.a)-u t.c| < |u (.inr t.b)-u t.c|
  · have yes : S.order c = true := by rw [f]; exact decide_eq_true w
    simp only [arranged,yes]
    exact ⟨m.symm,w.le⟩
  have no : S.order c = false := by rw [f]; exact decide_eq_false w
  simp only [arranged,no]
  exact ⟨m,le_of_not_gt w⟩

variable {plan : (Ordinary A.WallIndex sel → Bool) → A.Design sel}

theorem StockPlan.autoSigns (k : D.StockPlan X pos x plan n) (g : D.Built X pos δ w ε)
    (p : 0 < η) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ᶠ depth : ℝ in 𝓝[>] 0,
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
        D.AngleSigns X pos δ (plan (D.autoOrder X pos x h ν)) h ν depth d r η := by
  have a : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ o, ∀ᶠ ν : ℝ in 𝓝[>] 0, D.DistinctMark (plan o) h ν X pos :=
    eventually_all.mpr fun o => (k.ready o).2.2.mark_clear
  have b : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ o, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ i,
      h < η * D.maximumSpan X pos (plan o) h ν i :=
    eventually_all.mpr fun o => (k.ready o).2.2.span_wide p
  have c : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ o, ∀ᶠ ν : ℝ in 𝓝[>] 0, D.DistinctOld (plan o) h ν X pos :=
    eventually_all.mpr fun o => (k.ready o).2.2.old_clear g
  filter_upwards [a,b,c,self_mem_nhdsWithin] with h m l e hp
  filter_upwards [eventually_all.mpr m,eventually_all.mpr l,eventually_all.mpr e] with ν u v q
  let o : Ordinary A.WallIndex sel → Bool := D.autoOrder X pos x h ν
  have y := k.ready o
  have t := automatic y.1 y.2.1 (q o)
  have j : D.AllEdges X pos δ (plan o) h ν 0 0 0 η := t.parallel (u o) (v o) hp p g
  filter_upwards [g.edges j] with depth j
  filter_upwards [j] with d j
  exact j.mono fun _ w => angles_iff.mpr w

variable (a : D.TwinRoof X pos δ S s h ν depth d r h' ν' depth' d' r' n)
include a

theorem TwinRoof.origin (q : ∀ b, SmallRat2 n (X 0 b)) (t : ∀ b, SmallRat3 n (pos 0 b)) :
    D.TwinRoof X pos (fun _ => 1) S s h ν 0 0 0 h' ν' 0 0 0 n :=
  ⟨a.data,fun b => .fixed (q b),fun b => .fixed (t b),Twin.one n,a.high,a.opening,
    Twin.zero n,Twin.zero n,a.center,a.cuts,a.grid,a.prepared⟩

theorem TwinRoof.auto (q : ∀ b, SmallRat2 n (X 0 b)) (t : ∀ b, SmallRat3 n (pos 0 b))
    (e : S.center = x) (agree : Agrees s (3000000*(n+1))) :
    D.autoOrder X pos x h ν (sel := sel) = D.autoOrder X pos x h' ν' := by
  subst x
  funext c
  let u := A.plan.roof A.plates.special c.val
  have l (i) : Twin s (1100*(n+1)) (D.oldLine X pos S.center h ν i)
      (D.oldLine X pos S.center h' ν' i) := ((a.origin q t).platform i).1
  have i := ((l (.inr u.a)).sub (l u.c)).abs
  have j := ((l (.inr u.b)).sub (l u.c)).abs
  exact decide_eq_decide.mpr (i.lt j agree (by omega))

end VertexDecision.Cap.Pins.Parameters
