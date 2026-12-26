import VertexDecision.TuneNumbers
import VertexDecision.DyadicScale

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plates Outline DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K] {n m : ℕ}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {δ : ℝ → ℝ}
variable {w : U → ℝ} {B M L t ε ρ : ℝ} {j : A.Tile} {D : A.Parameters}

structure TuneCost (D : A.Parameters) (n : ℕ) (L M t ε ρ : ℝ) : Prop where
  wall : D.Cost n
  box : SmallRat n L
  scale : SmallRat n M
  height : SmallRat n t
  eps : SmallRat n ε
  slack : SmallRat n ρ

def tuneBits (n r u : ℕ) := (constructionBits 0 0+1)*(2000*(n+r+u+1))

omit [Fintype U] [Fintype K] [Fintype R] in
theorem TuneCost.mono (e : D.TuneCost n L M t ε ρ) (h : n ≤ m) : D.TuneCost m L M t ε ρ :=
  ⟨e.wall.mono h,e.box.mono h,e.scale.mono h,e.height.mono h,e.eps.mono h,e.slack.mono h⟩

theorem tuneBits_mono {r r' u u' : ℕ} (a : n ≤ m) (b : r ≤ r') (c : u ≤ u') :
    tuneBits n r u ≤ tuneBits m r' u' := by unfold tuneBits;gcongr

set_option maxHeartbeats 550000 in
private theorem prices {r u : ℕ} {B : ℚ} (radius : SmallRat n B)
    {R₀ : ℝ} (qR : SmallRat (n+8+u+212*r) R₀) :
    let L := (2:ℝ)^(n+5)
    let ρ := (2^(3*n+6):ℝ)⁻¹
    let M := max 10000 (480*R₀/(6*ρ))
    let t := max (8*((B:ℝ)+4*L)) (2*M*R₀)
    let ε := min ρ (min (1/16) (DiskArms.tilt M/32))
    let N := 1500*(n+r+u+1)
    SmallRat N M ∧ SmallRat N t ∧ SmallRat N ε := by
  intro L ρ M t ε N
  have qρ : SmallRat (3*n+6) ρ := (SmallRat.power _).inv
  have four : SmallRat 2 4 := by simpa using SmallRat.nat 4 (n := 2) (by decide)
  have six : SmallRat 3 6 := by simpa using SmallRat.nat 6 (n := 3) (by decide)
  have eight : SmallRat 3 8 := by simpa using SmallRat.nat 8 (n := 3) (by decide)
  have sixteen : SmallRat 4 16 := by simpa using SmallRat.nat 16 (n := 4) (by decide)
  have thirty : SmallRat 5 32 := by simpa using SmallRat.nat 32 (n := 5) (by decide)
  have q480 : SmallRat 9 480 := by simpa using SmallRat.nat 480 (n := 9) (by decide)
  have q1000 : SmallRat 10 1000 := by simpa using SmallRat.nat 1000 (n := 10) (by decide)
  have q10000 : SmallRat 14 10000 := by simpa using SmallRat.nat 10000 (n := 14) (by decide)
  have qL : SmallRat (n+5) L := SmallRat.power _
  have qM : SmallRat (5*n+212*r+u+30) M :=
    (q10000.mono (by omega)).max (((q480.mul qR).div (six.mul qρ)).mono (by omega))
  have qt : SmallRat N t :=
    ((eight.mul (radius.add (four.mul qL))).mono (by unfold N;omega)).max
      (((SmallRat.two.mul qM).mul qR).mono (by unfold N;omega))
  have qε : SmallRat N ε :=
    (qρ.mono (by unfold N;omega)).min ((((SmallRat.one 0).div sixteen).mono
      (by unfold N;omega)).min ((((SmallRat.one 0).div (q1000.mul qM)).div thirty).mono
      (by unfold N;omega)))
  exact ⟨qM.mono (by unfold N;omega),qt,qε⟩

private theorem scale_gap {ρ : ℝ} (p : 0 < ρ) (R₀ : ℝ) :
    let M := max 10000 (480*R₀/(6*ρ))
    let ε := min ρ (min (1/16) (DiskArms.tilt M/32))
    10000 ≤ M ∧ 3*DiskArms.theta M*R₀ ≤ 6*ρ ∧ 0 < ε ∧
    ε ≤ ρ ∧ ε ≤ 1/16 ∧ 32*ε ≤ DiskArms.tilt M := by
  intro M ε
  have large : 10000 ≤ M := le_max_left _ _
  have mp : 0 < M := by linarith
  have tiny : 3*DiskArms.theta M*R₀ ≤ 6*ρ := by
    have a : 480*R₀/(6*ρ) ≤ M := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at a
    rw [DiskArms.theta,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ mp]
    linarith
  have e : 0 < ε := by unfold ε DiskArms.tilt;positivity
  have a : ε ≤ ρ := min_le_left _ _
  have c : ε ≤ 1/16 := (min_le_right _ _).trans (min_le_left _ _)
  have v : ε ≤ DiskArms.tilt M/32 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨large,tiny,e,a,c,by linarith only [v]⟩

private theorem price_bound_aux (n r u C : ℕ) :
    let N := 1500*(n+r+u+1)
    let m := (C+1)*(2000*(n+r+u+1))
    N ≤ m ∧ C*(N+r+1) ≤ m := by
  intro N m
  have j : N+r+1 ≤ 2000*(n+r+u+1) := by unfold N;omega
  exact ⟨le_trans (le_trans (Nat.le_add_right _ r) (le_trans (Nat.le_succ _) j))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos C)),Nat.mul_le_mul (Nat.le_succ _) j⟩

private theorem price_bound (n r u : ℕ) :
    let N := 1500*(n+r+u+1)
    N ≤ tuneBits n r u ∧ constructionBits N r ≤ tuneBits n r u := by
  have h := price_bound_aux n r u (constructionBits 0 0)
  exact ⟨h.1,(construction_linear _ r).trans h.2⟩

set_option maxHeartbeats 550000 in
private theorem tune_grid_core (f : A.UprightFamily X pos δ w) (sel : Nonroot j → Fin 3)
    (x : ∀ b, SmallRat2 n (X 0 b)) (z : ∀ b, SmallRat3 n (pos 0 b))
    (width : ∀ u, SmallRat n (w u)) {B : ℚ} (radius : SmallRat n B)
    {g : Dyadic.Layout R (4*Fintype.card R)} (valid : g.Valid A (X 0) (pos 0))
    (schedule : Dyadic.Scale)
    (vals :
      let L := (2:ℝ)^(n+5)
      let ρ := (2^(3*n+6):ℝ)⁻¹
      let r := Shell.range U (SurfaceE A.WallIndex sel) (4*L)
      let M := max 10000 (480*r/(6*ρ))
      (schedule.H:ℝ) = 2^(n+4) ∧ (schedule.L:ℝ) = L ∧ (schedule.M:ℝ) = M ∧
      (schedule.t:ℝ) = max (8*((B:ℝ)+4*L)) (2*M*r) ∧
      (schedule.ε:ℝ) = min ρ (min (1/16) (DiskArms.tilt M/32)) ∧ (schedule.ρ:ℝ) = ρ) :
    let N := 1500*(n+Fintype.card R+Fintype.card U+1)
    let D := g.program A N schedule.H schedule.ε
    D.Tuned X pos δ w sel B schedule.L schedule.M schedule.t schedule.ε schedule.ρ ∧
      D.TuneCost (tuneBits n (Fintype.card R) (Fintype.card U)) schedule.L schedule.M schedule.t schedule.ε schedule.ρ := by
  intro N D
  let H := (2:ℝ)^(n+4)
  let L := (2:ℝ)^(n+5)
  let ρ := (2^(3*n+6):ℝ)⁻¹
  obtain ⟨tall,high,b⟩ := tall_cost x z radius
  have p : 0 < ρ := by unfold ρ;positivity
  have qρ : SmallRat (3*n+6) ρ := (SmallRat.power _).inv
  have s := slack_cost f x width
  let R₀ := Shell.range U (SurfaceE A.WallIndex sel) (4*L)
  let M := max 10000 (480*R₀/(6*ρ))
  let t := max (8*((B:ℝ)+4*L)) (2*M*R₀)
  let ε := min ρ (min (1/16) (DiskArms.tilt M/32))
  obtain ⟨large,tiny,e,a,c,v⟩ := scale_gap p R₀
  have gap : A.slack (X 0) w ε := fun v u h => by linarith only [s v u h,a]
  have qL : SmallRat (n+5) L := SmallRat.power _
  obtain ⟨qM,qt,qε⟩ := prices radius (range_cost (A:=A) sel qL)
  have lo : n ≤ N := by unfold N;omega
  obtain ⟨qH',qL',qM',qt',qε',qρ'⟩ := vals
  change (schedule.H:ℝ) = H at qH'
  change (schedule.L:ℝ) = L at qL'
  change (schedule.M:ℝ) = M at qM'
  change (schedule.t:ℝ) = t at qt'
  change (schedule.ε:ℝ) = ε at qε'
  change (schedule.ρ:ℝ) = ρ at qρ'
  obtain ⟨eq,good,bend,cost⟩ := f.build_grid valid (H:=schedule.H) (ε:=schedule.ε)
    (by rwa [qε']) (by rw [qH'];exact tall) (by rw [qε'];exact gap)
    (fun b => (x b).mono lo) (fun b => (z b).mono lo)
    (by rw [qH'];exact (SmallRat.power _).mono (by unfold N;omega)) (by rw [qε'];exact qε)
  have rfl' : D.H = H := eq.trans qH'
  rw [qH'] at bend
  rw [qε'] at good
  rw [qL',qM',qt',qε',qρ']
  obtain ⟨nb,bound⟩ := price_bound n (Fintype.card R) (Fintype.card U)
  exact ⟨⟨good,by rw [rfl'];exact bend,rfl'.symm ▸ high,rfl'.symm ▸ b,
    s,a,c,v,large,qM.toRat,qt.toRat,tiny,le_max_right _ _,le_max_left _ _⟩,
    cost.mono bound,qL.mono (le_trans (by omega) nb),qM.mono nb,
    qt.mono nb,qε.mono nb,qρ.mono (le_trans (by omega) nb)⟩

theorem tune_grid (f : A.UprightFamily X pos δ w) (sel : Nonroot j → Fin 3)
    (x : ∀ b, SmallRat2 n (X 0 b)) (z : ∀ b, SmallRat3 n (pos 0 b))
    (width : ∀ u, SmallRat n (w u)) {B : ℚ} (radius : SmallRat n B)
    {g : Dyadic.Layout R (4*Fintype.card R)} (valid : g.Valid A (X 0) (pos 0)) :
    let p := Dyadic.scale n (Fintype.card (Shell.Core U (SurfaceE A.WallIndex sel))) B
    let N := 1500*(n+Fintype.card R+Fintype.card U+1)
    let D := g.program A N p.H p.ε
    D.Tuned X pos δ w sel B p.L p.M p.t p.ε p.ρ ∧
      D.TuneCost (tuneBits n (Fintype.card R) (Fintype.card U)) p.L p.M p.t p.ε p.ρ := by
  exact tune_grid_core f sel x z width radius valid _ (Dyadic.scale_ok n
    (Fintype.card (Shell.Core U (SurfaceE A.WallIndex sel))) B)

theorem tune_cost (f : A.UprightFamily X pos δ w) (sel : Nonroot j → Fin 3)
    (x : ∀ b, SmallRat2 n (X 0 b)) (z : ∀ b, SmallRat3 n (pos 0 b))
    (width : ∀ u, SmallRat n (w u)) (radius : SmallRat n B) :
    ∃ (D : A.Parameters) (L M t ε ρ : ℝ), D.Tuned X pos δ w sel B L M t ε ρ ∧
      D.TuneCost (tuneBits n (Fintype.card R) (Fintype.card U)) L M t ε ρ := by
  obtain ⟨g,v⟩ := Dyadic.Layout.exists_data (A:=A) x z
  obtain ⟨b,hb⟩ := radius.toRat
  subst B
  exact ⟨_,_,_,_,_,_,tune_grid f sel x z width radius v⟩

end VertexDecision.Cap.Pins.Parameters
