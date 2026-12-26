import VertexDecision.TwinPattern
import VertexDecision.AngleSigns
import VertexDecision.StockPlan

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

structure TwinRoof (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (S : A.Design sel) (s : Seeds)
    (h ν depth d r h' ν' depth' d' r' : ℝ) (n : ℕ) : Prop where
  data : D.Cost n
  view : ∀ b, Twin2 s n (X d b) (X d' b)
  base : ∀ b, Twin3 s n (pos d b) (pos d' b)
  shrink : Twin s n (δ d) (δ d')
  high : Twin s n h h'
  opening : Twin s n ν ν'
  clip : Twin s n depth depth'
  curve : Twin s n r r'
  center : ∀ i, SmallRat2 n (S.center i)
  cuts : ∀ i, Profile.Cost n (S.patch i)
  grid : A.sizeGrid sel ≤ n
  prepared : D.Prepared X pos S

variable {plan : (Ordinary A.WallIndex sel → Bool) → A.Design sel}

theorem StockPlan.twin (a : D.StockPlan X pos x plan n)
    (c : D.Cost m) (q : ∀ b, Twin2 s m (X d b) (X d' b)) (t : ∀ b, Twin3 s m (pos d b) (pos d' b))
    (z : Twin s m (δ d) (δ d')) (qh : Twin s m h h') (qν : Twin s m ν ν')
    (qd : Twin s m depth depth') (qr : Twin s m r r') (o : Ordinary A.WallIndex sel → Bool) :
    D.TwinRoof X pos δ (plan o) s h ν depth d r h' ν' depth' d' r' (m+planBits A sel n) := by
  have e := Nat.le_add_right m (planBits A sel n)
  refine ⟨c.mono e,fun b => (q b).mono e,fun b => (t b).mono e,z.mono e,
    qh.mono e,qν.mono e,qd.mono e,qr.mono e,?_,?_,?_,(a.ready o).2.2⟩
  · intro i
    rw [(a.ready o).1]
    exact (a.center i).mono (Nat.le_add_left _ _)
  · exact fun i => (a.cuts o i).mono (by unfold planBits;omega)
  unfold planBits
  omega

variable (a : D.TwinRoof X pos δ S s h ν depth d r h' ν' depth' d' r' n)
include a

theorem TwinRoof.mono (u : n ≤ m) : D.TwinRoof X pos δ S s h ν depth d r h' ν' depth' d' r' m :=
  ⟨a.data.mono u,fun b => (a.view b).mono u,fun b => (a.base b).mono u,a.shrink.mono u,
    a.high.mono u,a.opening.mono u,a.clip.mono u,a.curve.mono u,fun i => (a.center i).mono u,
    fun i => (a.cuts i).mono u,a.grid.trans u,a.prepared⟩

theorem TwinRoof.platform (y : Corner (Belt R) A.Tile A.WallIndex) :
    Twin3 s (1100*(n+1)) (D.platform X pos δ S h ν d r y) (D.platform X pos δ S h' ν' d' r' y) := by
  have low := a.data.twinLow a.view a.base
  have center (i : A.Tile) : Twin2 s n (S.center i) (S.center i) := .fixed (a.center i)
  have hub (t : Side A.Tile) : Twin2 s (23*(n+1)) (D.centers X pos S ν d t) (D.centers X pos S ν' d' t) :=
    ((center t.2).add (((center t.2).sub (low _)).smul a.opening)).mono (by omega)
  have mouth := a.data.twinLifted a.view a.base a.high a.curve
  have dip (b p) : Twin2 s (1090*(n+1)) (D.dips X pos S h ν d r (b,p)) (D.dips X pos S h' ν' d' r' (b,p)) :=
    (((((mouth b p false).add (mouth b p true)).smul Twin.two.inv).smul
      ((Twin.one 0).sub a.opening)).add ((hub _).smul a.opening)).mono (by omega)
  have H : Twin s (20*(n+1)) (D.upperLine h r) (D.upperLine h' r') :=
    ((Twin.fixed a.data.height).add (a.high.mul ((Twin.one 0).add a.curve))).mono (by omega)
  have Q := a.data.twinEdgeZ a.high a.curve
  have point {v v' : V2} {z z' : ℝ} (l : Twin2 s (1090*(n+1)) v v') (k : Twin s (20*(n+1)) z z') :
      Twin3 s (1100*(n+1)) (realize (δ d) z v) (realize (δ d') z' v') :=
    ⟨l.1.mono (by omega),(a.shrink.mul l.2).mono (by omega),k.mono (by omega)⟩
  have mid (b p i) : Twin3 s (1100*(n+1))
      (realize (δ d) (D.markZ h r b p i)
        (slotPlan (D.lifted X pos h r d) (D.dips X pos S h ν d r) b p i))
      (realize (δ d') (D.markZ h' r' b p i)
        (slotPlan (D.lifted X pos h' r' d') (D.dips X pos S h' ν' d' r') b p i)) := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact point ((mouth b p false).mono (by omega)) (Q b p false)
    · exact point (dip b p) H
    exact point ((mouth b p true).mono (by omega)) (Q b p true)
  rcases y with t|⟨k,(t|p)|p⟩
  · exact point ((low t).mono (by omega)) ((Twin.fixed a.data.height).mono (by omega))
  · exact point ((hub (k,t)).mono (by omega)) H
  · exact mid false p k
  exact mid true p k

theorem TwinRoof.shape (τ : A.Lift sel) (c) (i : Socket) :
    Twin3 s (53000*(n+1)) (D.shapeAt X pos δ S h ν depth d r τ c i)
      (D.shapeAt X pos δ S h' ν' depth' d' r' τ c i) := by
  let L := A.plan.arranged A.plates.special sel S.order
  have integer (l : ℕ) (p : l ≤ A.sizeGrid sel) : Twin s n (l:ℝ) (l:ℝ) :=
    .fixed ((SmallRat.count l).mono (p.trans a.grid))
  have z : Twin s (1100*(n+1)) (D.upperLine h r + nudgeHeight (τ c) r)
      (D.upperLine h' r' + nudgeHeight (τ c) r') :=
    (((Twin.fixed a.data.height).add (a.high.mul ((Twin.one 0).add a.curve))).add
      ((a.curve.mul ((integer (τ c).val (τ c).isLt.le).add (Twin.one 0))).div
        ((integer _ le_rfl).add (Twin.one 0)))).mono (by omega)
  exact (Pattern.twin ((a.cuts c).mono (by omega : n ≤ 1100*(n+1))) (a.prepared.equal c)
    (a.platform (.inr (L c).a)) (a.platform (.inr (L c).b)) (a.platform (L c).c)
    z (a.curve.mono (by omega)) (a.clip.mono (by omega)) (L c).c.isLeft i).mono (by omega)

theorem TwinRoof.real (τ : A.Lift sel) (e : A.Bank sel) (i : Fin 3) :
    Twin3 s (53000*(n+1)) (D.realPoint X pos δ S h ν depth d r τ e i)
      (D.realPoint X pos δ S h' ν' depth' d' r' τ e i) := by
  rcases e with b|⟨m,c⟩
  · exact (a.platform (.inr (i,b))).mono (by omega)
  exact a.shape τ c (.inr (m,i))

variable [Fintype K] [Fintype U] {C C' : Cladding A.WallIndex sel}

theorem TwinRoof.assigned (e : D.Deck X pos δ S h ν depth d r τ C)
    (e' : D.Deck X pos δ S h' ν' depth' d' r' τ C') (y) :
    Twin3 s (53000*(n+1)) (assign (pos d) (D.platform X pos δ S h ν d r) C y)
      (assign (pos d') (D.platform X pos δ S h' ν' d' r') C' y) := by
  rcases y with (t|⟨i,b⟩)|v
  · exact (a.platform (.inl t)).mono (by omega)
  · change Twin3 _ _ (topPos (D.platform X pos δ S h ν d r) C (.inr (i,b)))
      (topPos (D.platform X pos δ S h' ν' d' r') C' (.inr (i,b)))
    simp only [topPos]
    cases read b with
    | inl o => exact (a.platform (.inr (i,o))).mono (by omega)
    | inr z =>
      rcases z with ⟨m,c⟩
      change Twin3 _ _ (C.loc c (.inr (m,i))) (C'.loc c (.inr (m,i)))
      rw [e.rim,e'.rim]
      exact a.real τ _ _
  exact (a.base v).mono (by omega)

end VertexDecision.Cap.Pins.Parameters
