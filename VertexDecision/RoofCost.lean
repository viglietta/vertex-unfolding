import VertexDecision.PatternCost
import VertexDecision.DeckInstall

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

structure RoofCost (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (S : A.Design sel) (h ν depth d r : ℝ) (n : ℕ) : Prop where
  data : D.Cost n
  view : ∀ b, SmallRat2 n (X d b)
  base : ∀ b, SmallRat3 n (pos d b)
  shrink : SmallRat n (δ d)
  high : SmallRat n h
  opening : SmallRat n ν
  clip : SmallRat n depth
  curve : SmallRat n r
  center : ∀ i, SmallRat2 n (S.center i)
  cuts : ∀ i, Profile.Cost n (S.patch i)
  grid : A.sizeGrid sel ≤ n

variable (a : D.RoofCost X pos δ S h ν depth d r n)
include a

theorem RoofCost.mono (u : n ≤ m) : D.RoofCost X pos δ S h ν depth d r m :=
  ⟨a.data.mono u,fun b => (a.view b).mono u,fun b => (a.base b).mono u,a.shrink.mono u,
    a.high.mono u,a.opening.mono u,a.clip.mono u,a.curve.mono u,fun i => (a.center i).mono u,
    fun i => (a.cuts i).mono u,a.grid.trans u⟩

theorem RoofCost.platform (y : Corner (Belt R) A.Tile A.WallIndex) :
    SmallRat3 (1100*(n+1)) (D.platform X pos δ S h ν d r y) := by
  have low := a.data.low a.view a.base
  have hub (t : Side A.Tile) : SmallRat2 (23*(n+1)) (D.centers X pos S ν d t) :=
    ((a.center t.2).add (((a.center t.2).sub (low _)).smul a.opening)).mono (by omega)
  have mouth := a.data.lifted a.view a.base a.high a.curve
  have dip (b p) : SmallRat2 (1090*(n+1)) (D.dips X pos S h ν d r (b,p)) :=
    (((((mouth b p false).add (mouth b p true)).smul SmallRat.two.inv).smul
      ((SmallRat.one 0).sub a.opening)).add ((hub _).smul a.opening)).mono (by omega)
  have H : SmallRat (20*(n+1)) (D.upperLine h r) :=
    (a.data.height.add (a.high.mul ((SmallRat.one 0).add a.curve))).mono (by omega)
  have Q := a.data.edgeZ a.high a.curve
  have point {v : V2} {z : ℝ} (l : SmallRat2 (1090*(n+1)) v) (k : SmallRat (20*(n+1)) z) :
      SmallRat3 (1100*(n+1)) (realize (δ d) z v) :=
    ⟨l.1.mono (by omega),(a.shrink.mul l.2).mono (by omega),k.mono (by omega)⟩
  have mid (b p i) : SmallRat3 (1100*(n+1)) (realize (δ d) (D.markZ h r b p i)
      (slotPlan (D.lifted X pos h r d) (D.dips X pos S h ν d r) b p i)) := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact point ((mouth b p false).mono (by omega)) (Q b p false)
    · exact point (dip b p) H
    exact point ((mouth b p true).mono (by omega)) (Q b p true)
  rcases y with t|⟨k,(t|p)|p⟩
  · exact point ((low t).mono (by omega)) (a.data.height.mono (by omega))
  · exact point ((hub (k,t)).mono (by omega)) H
  · exact mid false p k
  exact mid true p k

theorem RoofCost.real (f : D.Prepared X pos S) (τ : A.Lift sel) (e : A.Bank sel) (i : Fin 3) :
    SmallRat3 (53000*(n+1)) (D.realPoint X pos δ S h ν depth d r τ e i) := by
  rcases e with b|⟨m,c⟩
  · exact (a.platform (.inr (i,b))).mono (by omega)
  let L := A.plan.arranged A.plates.special sel S.order
  have integer (l : ℕ) (p : l ≤ A.sizeGrid sel) : SmallRat n (l:ℝ) :=
    (SmallRat.count l).mono (p.trans a.grid)
  have z : SmallRat (1100*(n+1)) (D.upperLine h r + nudgeHeight (τ c) r) :=
    ((a.data.height.add (a.high.mul ((SmallRat.one 0).add a.curve))).add
      ((a.curve.mul ((integer (τ c).val (τ c).isLt.le).add (SmallRat.one 0))).div
        ((integer _ le_rfl).add (SmallRat.one 0)))).mono (by omega)
  exact (Pattern.cost ((a.cuts c).mono (by omega : n ≤ 1100*(n+1))) (f.equal c)
    (a.platform (.inr (L c).a)) (a.platform (.inr (L c).b)) (a.platform (L c).c)
    z (a.curve.mono (by omega)) (a.clip.mono (by omega)) (L c).c.isLeft m i).mono (by omega)

variable [Fintype K] [Fintype U] {C : Cladding A.WallIndex sel}

theorem RoofCost.assigned (f : D.Prepared X pos S) (e : D.Deck X pos δ S h ν depth d r τ C) (y) :
    SmallRat3 (53000*(n+1)) (assign (pos d) (D.platform X pos δ S h ν d r) C y) := by
  rcases y with (t|⟨i,b⟩)|v
  · exact (a.platform (.inl t)).mono (by omega)
  · change SmallRat3 _ (topPos (D.platform X pos δ S h ν d r) C (.inr (i,b)))
    rw [topPos]
    cases read b with
    | inl o => exact (a.platform (.inr (i,o))).mono (by omega)
    | inr z =>
      rcases z with ⟨m,c⟩
      change SmallRat3 _ (C.loc c (.inr (m,i)))
      rw [e.rim]
      exact a.real f τ _ _
  exact (a.base v).mono (by omega)

end VertexDecision.Cap.Pins.Parameters
