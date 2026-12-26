import VertexDecision.ScaleWidth
import VertexDecision.ClockLimits

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Plates Tilt DiskSection.Alg

def widthCap (b j : ℕ) :=
  let r := 45*b
  let t := 1500*(j+r+4*b+1)
  let s := Jet.bits 0*(t+1)
  let w := 41*(2*(3*s)+4*r+3+1)
  200*(j+16) + 15*(j+3*j+9544*b+22) +
    Dyadic.shiftBits (4*r) (2*t+1) s Dyadic.rayWidth +
    Dyadic.speedBits (41*(j+1)) w (4*r) (Dyadic.Layout.rowWidth j)

def initialWidth (n b : ℕ) := widthCap b (fixedBits n b)

theorem widthCap_mono {b j b' j' : ℕ} (a : b ≤ b') (c : j ≤ j') :
    widthCap b j ≤ widthCap b' j' := by
  dsimp only [widthCap,Dyadic.shiftBits,Dyadic.speedBits,Dyadic.rateWidth,Dyadic.Layout.rowWidth]
  gcongr

theorem initialWidth_mono {n b n' b' : ℕ} (a : n ≤ n') (c : b ≤ b') :
    initialWidth n b ≤ initialWidth n' b' := widthCap_mono c (fixedBits_mono a c)

private theorem cap_bounds {b j h r u : ℕ} (t : h ≤ j) (p : r ≤ 45*b) (v : u ≤ 4*b) :
    let N := 1500*(h+r+u+1)
    let W := widthCap b j
    200*(j+16) ≤ W ∧
    15*(j+3*h+(u+212*r-74)+22) ≤ W ∧
    Dyadic.shiftBits (4*r) (2*N+1) (Jet.bits N) Dyadic.rayWidth ≤ W ∧
    Dyadic.speedBits (41*(j+1)) (Dyadic.weight N r) (4*r) (Dyadic.Layout.rowWidth j) ≤ W := by
  intro N W
  let N' := 1500*(j+45*b+4*b+1)
  have a : N ≤ N' := by unfold N N';omega
  have z := (Jet.bits_linear N).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right a 1))
  dsimp only [W,widthCap]
  refine ⟨?_,?_,?_,?_⟩
  · exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · apply le_trans _ ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
      (Nat.le_add_right _ _)))
    omega
  · apply le_trans _ ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    unfold Dyadic.shiftBits
    gcongr
  apply le_trans _ (Nat.le_add_left _ _)
  unfold Dyadic.speedBits Dyadic.rateWidth Dyadic.weight Jet.targetCost
  gcongr

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
variable [DecidableEq U] [DecidableEq K] [DecidableEq R]

structure StageWidths (A : Pins U K R) (r : R ≃ Fin (Fintype.card R))
    (k : K ≃ Fin (Fintype.card K)) (C M : R → P2) (F : U → P2)
    (n b W : ℕ) : Prop where
  pair : ∀ i j, (pairQ (C i) (C j)).peak ≤ 2^W
  rowSum : ∀ i (J : Finset R), SmallRat W ((∑ j ∈ J, (pairQ (C i) (C j)).val:ℚ):ℝ)
  tableSum : ∀ I J : Finset R, SmallRat W
    ((∑ i ∈ I, ∑ j ∈ J, (pairQ (C i) (C j)).val:ℚ):ℝ)
  planar : ∀ i u, let t := planQ 0 (F u) (M i)
    max t.1.peak (max t.2.1.peak t.2.2.peak) ≤ 2^W
  jumps : ∀ i (J : Finset K), let x := ∑ l ∈ J, (jumpClock A (order k) M F 0 i l).1
    SmallRat3 W (real3 x) ∧ SmallRat3 W (real3 (output (planQ 0 (F (A.owner i)) (M i))+x))
  checks : Dyadic.checkPeak (baseBits n b) (Fintype.card U+212*Fintype.card R-74)
    (radius (Fintype.card U) C) ≤ 2^W
  rays : ∀ v, let g := grid A (order k) M F (numbering r)
    let N := 1500*(baseBits n b+Fintype.card R+Fintype.card U+1)
    g.targetPeak N v ≤ 2^W
  low : ∀ v, let p := compile A r k C M F n b
    let g := grid A (order k) M F (numbering r)
    let y := g.lowClock p.head.H p.offset p.target v
    max y.1.peak y.2.peak ≤ 2^W
  wall : ∀ i, let g := grid A (order k) M F (numbering r)
    let N := 1500*(baseBits n b+Fintype.card R+Fintype.card U+1)
    let H := (compile A r k C M F n b).head.H
    let t := g.rowQ H (g.low N H) i
    max t.1.peak (max t.2.1.peak t.2.2.peak) ≤ 2^W
  rates : let g := grid A (order k) M F (numbering r)
    let N := 1500*(baseBits n b+Fintype.card R+Fintype.card U+1)
    let p := (compile A r k C M F n b).head
    Dyadic.RateLimits W (41*(fixedBits n b+1)) (Dyadic.weight N (Fintype.card R))
      p.ε (g.row N p.H)

open scoped Classical
set_option synthInstance.maxSize 16384

variable {A : Pins U K R} {task : Prop} {n b : ℕ} {C M : R → P2} {F : U → P2}
  {w : U → ℝ} {j : A.Tile}

private theorem weaken_rate {m b n d e : ℕ} {a : ℚ} {f : Fin m → Dyadic.Input}
    (h : Dyadic.RateLimits d b n a f) (v : d ≤ e) : Dyadic.RateLimits e b n a f :=
  ⟨fun _ => Dyadic.widen (h.rad _) v, fun _ => Dyadic.widen (h.search _) v,
    fun _ => Dyadic.widen (h.start _) v, fun _ _ _ => Dyadic.widen (h.origin _ _ _) v,
    fun _ _ => Dyadic.widen (h.trial _ _) v, fun _ _ => Dyadic.widen (h.finish _ _) v⟩

set_option maxHeartbeats 750000 in
theorem initial_width (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (sel : Nonroot j → Fin 3) :
    StageWidths A r k C M F n b (initialWidth n b) := by
  let t := compile A r k C M F n b
  let p := t.head
  let h := baseBits n b
  let m := fixedBits n b
  let W := initialWidth n b
  let N := 1500*(h+Fintype.card R+Fintype.card U+1)
  let g := grid A (order k) M F (numbering r)
  have ok := (compile_ok data capacity r k sel).2
  have v := grid_ok A (order k) M F (order_all k) (numbering r)
  have x (i : A.Bottom) := data.position (SmallRat.zero 0) i
  have e := PricedData.tree_base (A:=A) (n:=n) capacity 0 (by decide)
  have a (u) : SmallRat2 (2*N+1) (A.view M F 0 u) :=
    (x u).1.mono (e.trans (by unfold N h;omega))
  have z := PricedData.tree_le (A:=A) (n:=n) capacity 0 (by decide)
  have d : (t.offset:ℝ) = ((2^(Jet.bits N):ℝ)⁻¹)^3 := by
    change ((Dyadic.tol (Jet.bits N)^3:ℚ):ℝ) = _
    rw [Rat.cast_pow,Dyadic.tol_cast]
  have y (u) : SmallRat2 (20*(m+1)) (Dyadic.realPair (g.low N p.H u)) := by
    have q := ok.wall.low (X:=A.view M F) (pos:=A.solid M F) (d:=0)
      (fun i => (x i).1.mono z) (fun i => (x i).2.mono z) u
    change SmallRat2 _ (A.pick (A.view M F 0) (A.solid M F 0) p.H (t.offset:ℝ)
      (fun v => Dyadic.realPair (g.label N v)) u) at q
    rw [d] at q
    rw [v.low]
    exact q
  have xy (i) : SmallRat2 m (Dyadic.realPair (g.xy i)) := by
    rw [← v.site];exact (x _).1.mono z
  have zz (i) : SmallRat m (g.z i:ℝ) := by
    rw [← v.height];exact ((x _).2.mono z).2.2
  have qH : SmallRat m (p.H:ℝ) := ok.wall.height
  have qε : SmallRat m (p.ε:ℝ) := ok.eps
  have row := Dyadic.Layout.row_bits xy zz qH y
  have hm : h ≤ m := Nat.le_add_right _ _
  obtain ⟨bound,sc,ray,speed⟩ := cap_bounds hm
    (show Fintype.card R ≤ 45*b by omega) (show Fintype.card U ≤ 4*b by omega)
  change 200*(m+16) ≤ W at bound
  have lo : n ≤ m := (Nat.le_add_right n 5).trans (fixedBits_low n b)
  have mw : m ≤ W := by omega
  have normal : frameBits n (Fintype.card R) (Fintype.card U) ≤ m := by
    unfold treeBits placeBits layoutBits Tilt.planBits at z
    exact le_trans (by omega) z
  have rad := PricedData.radius_le (n:=n) capacity
  have small : SmallRat 0 ((0:ℚ):ℝ) := by rw [Rat.cast_zero];exact SmallRat.zero _
  have sr (k : Fin (4*Fintype.card R)) :
      SmallRat2 (41*(m+1)) (((g.row N p.H k).dx:ℝ),((g.row N p.H k).dy:ℝ)) := by
    unfold Dyadic.Layout.row
    simp only [Rat.cast_sub]
    exact ((y (g.advance (g.index.symm k))).sub (y (g.index.symm k))).mono (by omega)

  constructor
  · intro i l
    exact Dyadic.widen (sized_le (m:=15) (pairQ_sized (data.original i) (data.original l))
      (Nat.le_of_ble_eq_true rfl)) (show 15*(n+16) ≤ W by omega)
  · intro i J
    have e := (radius_prefix data.original (Fintype.card U) ∅ J).1 i
    refine e.mono (le_trans ?_ (rad.trans mw))
    have one : 1 ≤ Fintype.card R := Fintype.card_pos_iff.mpr ⟨A.root⟩
    have p := Nat.le_mul_of_pos_right ((4*(n+n+1)+2)*Fintype.card R+1) one
    unfold radiusBits
    omega
  · intro I J
    exact (radius_prefix data.original (Fintype.card U) I J).2.mono (rad.trans mw)
  · intro i u
    have l := planQ_sized (small.mono (Nat.zero_le m)) ((data.normal u).mono normal)
      ((data.rotated i).mono lo)
    exact Dyadic.widen (l.peak (planQ_le _ _ _)) bound
  · intro i J
    obtain ⟨u,l⟩ := project_prefix A (order k) small data.rotated data.normal i J
    have s : layoutBits 0 (frameBits n (Fintype.card R) (Fintype.card U)) n (Fintype.card K)
        ≤ W := le_trans (Nat.le_add_left _ _) (z.trans mw)
    exact ⟨u.mono (le_trans (by unfold layoutBits;omega) s),l.mono s⟩
  · have u : SmallRat m (radius (Fintype.card U) C:ℝ) := by
      rw [radius_eq A]
      exact data.fixed_radius capacity
    exact Dyadic.widen (Dyadic.checkPeak_le u ok.scale) sc
  · intro u
    exact Dyadic.widen (Dyadic.Layout.targetPeak_le v a u) ray
  · intro u
    exact Dyadic.widen (Dyadic.Layout.lowClock_peak xy zz qH
      (l:=t.offset) (t:=t.target) ok.wall.offset ok.wall.preset u) (show 50*(m+16) ≤ W by omega)
  · intro i
    have q : Dyadic.Layout.rowWidth m ≤ W := by
      change Dyadic.speedBits (41*(m+1)) _ _ (Dyadic.Layout.rowWidth m) ≤ W at speed
      unfold Dyadic.speedBits Dyadic.rateWidth at speed
      omega
    exact Dyadic.widen (row i).1 q
  exact weaken_rate (Dyadic.rate_limits (Dyadic.weight N (Fintype.card R))
    (qε.mono (by omega)) sr (fun i => (row i).2)) speed

end VertexDecision.Scan

namespace VertexDecision.Scan
open Cap Cap.Pins

variable {b : ℕ} (h : 1 ≤ b)
include h
local notation "c" => Growth.constant b
local notation "v" => Growth.linear b

private theorem tagGrowth {k n m k' n' m' : ℕ}
    (x : Growth b k k' 1) (p : Growth b n n' 4) (q : Growth b m m' 4) :
    Growth b (Dyadic.shiftBits k n m Dyadic.rayWidth)
      (Dyadic.shiftBits k' n' m' Dyadic.rayWidth) 4 := by
  have j := (p.add (((c 3).mul q).add (c 1) h) h).add (c 1) h
  have w := (((c Dyadic.rayWidth).mul j).add p h).add ((c 8).mul q) h
  exact (c 2).mul ((w.add ((c 2).mul x) h).add (c 5) h)

private theorem speedGrowth {k n m k' n' m' : ℕ}
    (x : Growth b k k' 1) (p : Growth b n n' 4) (q : Growth b m m' 4) :
    Growth b (Dyadic.speedBits (41*(n+1)) m k (Dyadic.Layout.rowWidth n))
      (Dyadic.speedBits (41*(n'+1)) m' k' (Dyadic.Layout.rowWidth n')) 4 := by
  have g := p.add (c 1) h
  have a := (c 41).mul g
  have d := (c 60).mul (((c 20).mul g).add (c 16) h)
  have f := ((((c 6).mul a).add ((c 4).mul q) h).add (c 11) h).add (c 16) h
  have l := ((((c 5).mul f).add d h).add ((c 4).mul x) h).add (c 20) h
  exact (c 15).mul (((c 7).mul (l.add (c 16) h)).add (c 16) h)

theorem initialWidth_growth (n : ℕ) :
    Growth b (initialWidth n b) (initialWidth n 1) 4 := by
  have j := Growth.fixed h n
  have r := (c 45).mul v
  have t := (c 1500).mul (((j.add r h).add ((c 4).mul v) h).add (c 1) h)
  have s := (c (Jet.bits 0)).mul (t.add (c 1) h)
  have u := ((c 2).mul ((c 3).mul s)).add ((c 4).mul r) h
  have w := (c 41).mul ((u.add (c 3) h).add (c 1) h)
  have a := (c 200).mul (j.add (c 16) h)
  have p := (c 15).mul (((j.add ((c 3).mul j) h).add ((c 9544).mul v) h).add (c 22) h)
  have z := tagGrowth h ((c 4).mul r) (((c 2).mul t).add (c 1) h) s
  exact (((a.add p h).add z h).add (speedGrowth h ((c 4).mul r) j w) h)

end VertexDecision.Scan
