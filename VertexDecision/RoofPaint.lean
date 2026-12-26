import VertexDecision.RoofDriver

noncomputable section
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

omit [Fintype U] [Fintype K] in
theorem lines_length (l : RoofSet A.Tile A.WallIndex) :
    (l.check sel).unique.length =
      3*Fintype.card (Ordinary A.WallIndex sel) + Fintype.card (Join j A.WallIndex) := by
  rw [Listing.length]
  simp only [GridSweep.Check,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

theorem paint_ok (data : A.PricedData task n C M F w)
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
    A.ReadyRun task (inputBits n (fixedBits n b) b) sel G out.order (GridSweep.xyz ∘ out.pos)
      a.M a.t := by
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
  exact data.deliver capacity le_rfl z cost hit tree k first next
    (fixed := u.fixed sel) (fun i => ok.roof _) lines full ⟨0,Nat.succ_pos _⟩ base bottom

end VertexDecision.Scan
