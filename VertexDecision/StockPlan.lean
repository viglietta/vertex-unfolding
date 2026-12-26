import VertexDecision.RoofCost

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

def planBits (A : Pins U K R) {j : A.Tile} (sel : Nonroot j → Fin 3) (n : ℕ) :=
  11000*(n+1) + designBits A sel + A.sizeGrid sel

structure StockPlan (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (x : A.Tile → V2) (plan : (Ordinary A.WallIndex sel → Bool) → A.Design sel) (n : ℕ) : Prop where
  ready : ∀ o, (plan o).center = x ∧ (plan o).order = o ∧ D.Prepared X pos (plan o)
  center : ∀ i, SmallRat2 (planBits A sel n) (x i)
  cuts : ∀ o c, Profile.Cost (designBits A sel) ((plan o).patch c)

theorem Built.plan (g : D.Built X pos δ w ε) (sel : Nonroot j → Fin 3)
    (c : D.Cost n) (q : ∀ b, SmallRat2 n (X 0 b)) (t : ∀ b, SmallRat3 n (pos 0 b)) :
    ∃ x, ∃ plan : (Ordinary A.WallIndex sel → Bool) → A.Design sel,
      D.StockPlan X pos x plan n := by
  obtain ⟨z,f,k⟩ := g.centers_cost (c.low q t)
  choose plan a b y u using fun o : Ordinary A.WallIndex sel → Bool => f.prepare_cost o
  refine ⟨z,plan,fun o => ⟨a o,b o,y o⟩,?_,u⟩
  intro i
  exact (k i).mono (by unfold planBits designBits;omega)

variable {plan : (Ordinary A.WallIndex sel → Bool) → A.Design sel}

theorem StockPlan.roof (a : D.StockPlan X pos x plan n)
    (c : D.Cost m) (q : ∀ b, SmallRat2 m (X d b)) (t : ∀ b, SmallRat3 m (pos d b))
    (z : SmallRat m (δ d)) (qh : SmallRat m h) (qν : SmallRat m ν)
    (qd : SmallRat m depth) (qr : SmallRat m r) (o : Ordinary A.WallIndex sel → Bool) :
    D.RoofCost X pos δ (plan o) h ν depth d r (m+planBits A sel n) := by
  have e := Nat.le_add_right m (planBits A sel n)
  refine ⟨c.mono e,fun b => (q b).mono e,fun b => (t b).mono e,z.mono e,
    qh.mono e,qν.mono e,qd.mono e,qr.mono e,?_,?_,?_⟩
  · intro i
    rw [(a.ready o).1]
    exact (a.center i).mono (Nat.le_add_left _ _)
  · exact fun i => (a.cuts o i).mono (by unfold planBits;omega)
  unfold planBits
  omega

theorem planBits_eq (sel : Nonroot j → Fin 3) (n : ℕ) :
    planBits A sel n = 11000*(n+1) + Fintype.card (Belt R) + 2*Fintype.card A.Tile +
      Fintype.card A.WallIndex + 8*Fintype.card (Ordinary A.WallIndex sel) + 6 := by
  unfold planBits designBits sizeGrid Join
  rw [Fintype.card_sum]
  have eq := card_nonroot j
  simp only [← Nat.card_eq_fintype_card] at eq ⊢
  omega


theorem planBits_exact [Fintype K] [Fintype U] (sel : Nonroot j → Fin 3) (n : ℕ) :
    planBits A sel n + 111 = 11000*(n+1) + 336*Fintype.card R := by
  have p : Fintype.card A.WallIndex + 1 = Fintype.card R*4 := by
    rw [← Fintype.card_option]
    exact A.plates.wall_count
  have q : Fintype.card (Belt R) = Fintype.card R * 4 := by
    unfold Belt
    rw [Fintype.card_prod,Fintype.card_fin]
  have a := A.exposed_count
  have b := (reduced_cap sel p a).2.2.1
  rw [planBits_eq]
  simp only [← Nat.card_eq_fintype_card] at p q a b ⊢
  omega

def roofBits (m n corners : ℕ) := 53000*(m+11000*(n+1)+336*corners+1)

theorem StockPlan.assigned [Fintype K] [Fintype U]
    (a : D.StockPlan X pos x plan n)
    (c : D.Cost m) (q : ∀ b, SmallRat2 m (X d b)) (t : ∀ b, SmallRat3 m (pos d b))
    (z : SmallRat m (δ d)) (qh : SmallRat m h) (qν : SmallRat m ν)
    (qd : SmallRat m depth) (qr : SmallRat m r) {o : Ordinary A.WallIndex sel → Bool}
    {C : Cladding A.WallIndex sel} (k : D.Deck X pos δ (plan o) h ν depth d r τ C) (y) :
    SmallRat3 (roofBits m n (Fintype.card R))
      (assign (pos d) (D.platform X pos δ (plan o) h ν d r) C y) := by
  apply ((a.roof c q t z qh qν qd qr o).assigned (a.ready o).2.2 k y).mono
  unfold roofBits
  have := planBits_exact sel n
  omega

end VertexDecision.Cap.Pins.Parameters
