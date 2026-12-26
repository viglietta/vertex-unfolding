import VertexDecision.UniversalWideTimeCopy
import VertexDecision.UniversalRampPrepare

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline Parameters Patch WallLine DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1550000
set_option maxRecDepth 4096

open Patch.Select Patch.GridSweep

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] {A : Pins U K R}
    {task : Prop} {n b m : ℕ} {C M : R → Tilt.P2} {F : U → Tilt.P2} {w : U → ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {G : Links A.Tile (Nonroot j)}
    {D : A.Parameters} {L Z t ε ρ : ℝ}



def Landing (A : Pins U K R) (M : R → Tilt.P2) (F : U → Tilt.P2) (w : U → ℝ)
    {j : A.Tile} (sel : Nonroot j → Fin 3) (_o : Ordinary A.WallIndex sel → Bool)
    (Y : CoreV (Plates.Belt R) A.WallIndex A.Bottom sel → V3) (H ε d : ℝ) :=
  let X := A.view M F
  let P := A.solid M F
  ∃ (D : A.Parameters) (h r : ℝ) (v : Apex A) (Z : Cladding A.WallIndex sel),
    D.H = H ∧ D.Built X P Tilt.scale w ε ∧ D.Aligned X P ε d ∧
    A.Upright (X d) (P d) (Tilt.scale d) w ∧
    D.Attached X P Tilt.scale h r d v ∧
    (∀ j, WallLine.Safe (D.frame X P d j) (Tilt.scale d) (D.rate j) h r ε) ∧
    h < 1/4 ∧ Y = Parameters.assign (P d) v Z

theorem Parameters.Executed.touchdown {S : A.Design sel} {h ν depth d r : ℝ} {τ : A.Lift sel}
    {Y : CoreV (Plates.Belt R) A.WallIndex A.Bottom sel → V3}
    (c : D.Executed (A.view M F) (A.solid M F) Tilt.scale w S (A.radius (Tilt.real2 ∘ C)) L Z ε ρ h ν depth d r τ)
    (z : D.Built (A.view M F) (A.solid M F) Tilt.scale w ε)
    (eq : ∀ E, D.Deck (A.view M F) (A.solid M F) Tilt.scale S h ν depth d r τ E → ∀ y,
      Y y = Parameters.assign (A.solid M F d)
        (D.platform (A.view M F) (A.solid M F) Tilt.scale S h ν d r) E y) :
    A.Landing M F w sel S.order Y D.H ε d := by
  obtain ⟨f,Z,rank,deck,_⟩ := c
  exact ⟨D,h,r,_,Z,rfl,z,f.aligned,f.upright,deck.placed,f.safe,f.upper,funext (eq Z deck)⟩

local notation "X" => A.view M F
local notation "P" => A.solid M F
local notation "B" => A.radius (Tilt.real2 ∘ C)
local notation "Markers" => UnitDisk A.WallIndex sel
local notation "N" => precision m b
local notation "T" => Sampling.tick (precision m b)

theorem PricedData.touchdown (a : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (bound : fixedBits n b ≤ m)
    (z : D.Tuned X P Tilt.scale w sel B L Z t ε ρ) (cost : D.TuneCost m L Z t ε ρ)
    (hit : A.plan.Hits G sel) (tree : G.Tree) [DecidableEq (Ordinary A.WallIndex sel)]
    {q : RecipeAt A sel} (k : D.Matches X P q)
    {u v : HeaderAt A}
    (old : D.Configuration X P Tilt.scale (T 0) (T 1) 0 0 u)
    (new : D.Configuration X P Tilt.scale (T 0) (T 1) (T 3) (T 4) v)
    {fixed : Join j A.WallIndex → Cap.Triangle (Plates.Belt R) A.Tile A.WallIndex}
    (ok : ∀ i, fixed i = A.plan.roof A.plates.special (Cap.chosen sel i))
    (rows : List (Check (Ordinary A.WallIndex sel) (Join j A.WallIndex))) (full : ∀ l, l ∈ rows)
    (init : Fin (A.sizeGrid sel)) (base : A.Bottom → Space)
    (bottom : ∀ i, xyz (base i) = P (T 3) i) :
    let p := 20*(m+1)
    let o := u.switches q p
    let Y := v.table q p o fixed (A.sizeGrid sel)
    let τ := GridSweep.sweep Y.score rows init q.steps
    A.Landing M F w sel o
      (xyz ∘ v.core q p o (Sampling.rational N 2) τ base) D.H ε (T 3) := by
  intro p o Y τ
  have zero := a.fixed_position capacity
  have stock := k.stock z.built cost.wall (fun i => (zero i).1.mono bound)
    (fun i => (zero i).2.mono bound)
  have e : o = D.autoOrder X P (cast2 ∘ q.centers p) (T 0) (T 1) :=
    old.switches k p
  have data : D.TableAt X P Tilt.scale (compile q p (D.autoOrder X P (cast2 ∘ q.centers p)
      (T 0) (T 1))) (T 0) (T 1) (T 3) (T 4) Y := by
    rw [← e]
    exact new.table k p o ok
  have c := a.run capacity bound le_rfl z cost hit tree stock data rows full q.steps k.steps init
  rw [← e] at c
  refine c.touchdown z.built ?_
  intro Z deck
  have v := new.core k p o τ (Sampling.rational N 2) base bottom (C := Z)
  rw [Sampling.real] at v
  exact v deck

end VertexDecision.Cap.Pins

namespace VertexDecision.Scan

open Cap Cap.Pins Cap.Patch Cap.Patch.Select Cap.Outline Cap.Pins.Parameters
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 260000

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] {A : Pins U K R}
    {task : Prop} {n b : ℕ} {C M : R → Tilt.P2} {F : U → Tilt.P2} {w : U → ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {G : Links A.Tile (Nonroot j)}
    [DecidableEq A.Tile] [DecidableEq A.WallIndex]

local notation "X" => A.view M F
local notation "P" => A.solid M F
local notation "B" => A.radius (Tilt.real2 ∘ C)
local notation "N" => precision (fixedBits n b) b
local notation "T" => Sampling.rational (precision (fixedBits n b) b)
local notation "W" => Sampling.tick (precision (fixedBits n b) b)

theorem land_paint (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (hit : A.plan.Hits G sel) (tree : G.Tree)
    {g f : Dyadic.Layout R (4*Fintype.card R)}
    (s : g.Valid A (X 0) (P 0)) (v : f.Valid A (X (W 3)) (P (W 3)))
    (J : ℕ) (a : Dyadic.Scale)
    (z : (g.program A J a.H a.ε).Tuned X P Tilt.scale w sel B a.L a.M a.t a.ε a.ρ)
    (cost : (g.program A J a.H a.ε).TuneCost (fixedBits n b) a.L a.M a.t a.ε a.ρ)
    {u : InputKey (Plates.Belt R) A.Tile A.WallIndex} (ok : u.Fits A.plan A.plates.special)
    (base : A.Bottom → Space) (bottom : ∀ i, GridSweep.xyz (base i) = P (W 3) i)
    (l : RoofSet A.Tile A.WallIndex)
    {t : ℕ} (rank : A.Tile → Fin t) (inj : Function.Injective rank)
    (size : t = Fintype.card A.Tile) :
    let q := u.recipe sel (g.low J a.H) rank l.tiles.unique
      ((List.finRange _).map g.index.symm) (l.ordinary sel).unique
    let p := g.header g J a.H a.ε (T 0) (T 1) 0 0 q.base u.key
    let h := g.header f J a.H a.ε (T 0) (T 1) (Tilt.scale (T 3)) (T 4) q.base u.key
    let lines := (l.check sel).unique
    let out := paint (fixedBits n b) p h base (T 2) (u.fixed sel) lines q lines.length
    A.Landing M F w sel out.order (GridSweep.xyz ∘ out.pos)
      a.H a.ε (W 3) := by
  subst t
  intro q p h lines
  have steps (i) : i ∈ (l.ordinary sel).unique := List.mem_dedup.mpr ((l.ordinary sel).all i)
  have full (i) : i ∈ lines := List.mem_dedup.mpr ((l.check sel).all i)
  let D := g.program A J a.H a.ε
  have k : D.Matches X P q := by
    refine ⟨fun i => s.low J a.H i,inj,ok.base,ok.shaft,fun i => ok.roof i.val,
      fun i => List.mem_dedup.mpr (l.tiles.all i),?_,steps,l.tiles.length,?_,?_⟩
    · intro i
      exact List.mem_map.mpr ⟨g.index i,List.mem_finRange _,g.index.symm_apply_apply i⟩
    · change ((List.finRange _).map g.index.symm).length = _
      simp [Plates.Belt,Fintype.card_prod,mul_comm]
    change (l.ordinary sel).unique.length = _
    simp only [Listing.length,← Nat.card_eq_fintype_card]
  have first : D.Configuration X P Tilt.scale (W 0) (W 1) 0 0 p := by
    have w := s.configuration g J a.H a.ε k ok.key (T 0) (T 1) 0 0
      (φ := Tilt.scale) (by simp [Tilt.scale])
    rw [Sampling.real,Sampling.real,Rat.cast_zero] at w
    exact w
  have next : D.Configuration X P Tilt.scale (W 0) (W 1) (W 3) (W 4) h := by
    have w := v.configuration g J a.H a.ε k ok.key (T 0) (T 1) (Tilt.scale (T 3)) (T 4)
      (φ := Tilt.scale) (by simp [Tilt.scale])
    rw [Sampling.real,Sampling.real,Sampling.real] at w
    exact w
  have e : lines.length = A.sizeGrid sel - 1 := by
    have z0 : lines.length = 3*Fintype.card (Ordinary A.WallIndex sel) +
        Fintype.card (Join j A.WallIndex) := lines_length l
    simp only [sizeGrid,Nat.add_sub_cancel,← Nat.card_eq_fintype_card] at z0 ⊢
    exact z0
  rw [e]
  exact data.touchdown capacity le_rfl z cost hit tree k first next
    (fixed := u.fixed sel) (fun i => ok.roof _) lines full ⟨0,Nat.succ_pos _⟩ base bottom

end VertexDecision.Scan

namespace VertexDecision.Scan
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 400000
open Cap Cap.Pins Cap.Patch Cap.Patch.Select

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))

variable {A} {task : Prop} {n b : ℕ} {C M : R → Tilt.P2} {F : U → Tilt.P2}
    {w : U → ℝ} {j : A.Tile} {sel : Nonroot j → Fin 3} {G : Links A.Tile (Nonroot j)}

open scoped Classical
theorem land_roof (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (hit : A.plan.Hits G sel) (tree : G.Tree) :
    let out := roof A r k C M F n b sel
    let head := (compile A r k C M F n b).head
    A.Landing M F w sel out.order
      (GridSweep.xyz ∘ out.pos) head.H head.ε (Sampling.tick (precision (fixedBits n b) b) 3) := by
  let J := 1500*(baseBits n b+Fintype.card R+Fintype.card U+1)
  let a := (compile A r k C M F n b).head
  let N := precision (fixedBits n b) b
  let d := Sampling.rational N 3
  let l := roofSet A (order k) (order_all k) r
  have z := compile_ok data capacity r k sel
  dsimp only at z
  have y := compile_eq A M F r k C n b
  dsimp only at y
  rw [y] at z
  have t := gridAt_ok A (order k) M F (order_all k) (numbering r) d
  have val : (d:ℝ) = Sampling.tick N 3 := Sampling.real _ _
  rw [val] at t
  let base := fun v : A.Bottom => Tilt.compress d (projection A (order k) M F d v.val)
  have eq (v) : GridSweep.xyz (base v) = A.solid M F (Sampling.tick N 3) v := by
    rw [← val]
    exact (projected_bottom A (order k) M F (order_all k) d v).2.symm
  exact land_paint data capacity hit tree
    (grid_ok A (order k) M F (order_all k) (numbering r)) t J a z.1 z.2
    (fits A (order k) (order_all k) r) base eq l (RoofSet.arrange l.tiles)
    (RoofSet.arrange_inj l.tiles) l.tiles.length

end VertexDecision.Scan
