import VertexDecision.TwinFrame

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

structure SetUp (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (S : A.Design sel) (h ν depth d r : ℝ) : Prop extends Staged D X pos S h ν d r where
  slots : ∀ i, Small (D.rate i) h r
  tiny : h < 1/4
  pr : 0 < r
  lr : r < 1/4
  pd : 0 < depth
  ld : depth < 1/3

theorem Built.setUp [Fintype U] (g : D.Built X pos δ w ε) (f : D.Prepared X pos S)
    (bend0 : A.Folded (X 0) (pos 0) D.H (D.low X pos 0)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ᶠ depth : ℝ in 𝓝[>] 0,
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, D.SetUp X pos S h ν depth d r := by
  have lt : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1/4 :=
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num) : ∀ᶠ d in 𝓝 (0:ℝ), d < 1/4).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [g.staged f bend0,g.small,lt] with h k c l
  filter_upwards [k] with ν a
  filter_upwards [lt,self_mem_nhdsWithin] with depth u p
  filter_upwards [a] with d b
  filter_upwards [b,lt,self_mem_nhdsWithin] with r z t v
  change 0 < r at v
  exact ⟨z,c r v.le (t.trans_le (by norm_num)).le,l,v,t,p,u.trans (by norm_num)⟩

theorem TwinRoof.setUp
    (a : D.TwinRoof X pos δ S s h ν depth d r h' ν' depth' d' r' n)
    (agree : Agrees s (3000000*(n+1))) (z : D.SetUp X pos S h ν depth d r) :
    D.SetUp X pos S h' ν' depth' d' r' := by
  have three : Twin s 2 3 3 := .fixed ⟨3,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
  have four : Twin s 2 4 4 := .fixed ⟨4,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
  have pr := (a.curve.pos agree (by omega)).mp z.pr
  have lr := (a.curve.lt ((Twin.one 0).div four) agree (by omega)).mp z.lr
  refine ⟨a.staged agree z.toStaged,?_,
    (a.high.lt ((Twin.one 0).div four) agree (by omega)).mp z.tiny,pr,lr,
    (a.clip.pos agree (by omega)).mp z.pd,
    (a.clip.lt ((Twin.one 0).div three) agree (by omega)).mp z.ld⟩
  intro i
  have m := z.slots i
  exact ⟨m.rate,(a.high.pos agree (by omega)).mp m.rise,
    ((((four.mul (.fixed (a.data.rate i))).mul a.high)).lt
      (Twin.one 0) agree (by omega)).mp m.close,pr.le,lr.le.trans (by norm_num)⟩

variable [Fintype U] [Fintype K] {G : Links A.Tile (Nonroot j)}
variable (z : D.SetUp X pos S h ν depth d r)
variable (o : A.plan.Overlay A.plates.special (D.low X pos d) (D.centers X pos S ν d)
  (D.lifted X pos h r d) (D.dips X pos S h ν d r) (δ d) (D.platform X pos δ S h ν d r))

local notation "P" => D.platform X pos δ S h ν d r
local notation "F" => deckFrame z.slots z.pr o

set_option maxHeartbeats 700000 in
theorem Built.deck_at (g : D.Built X pos δ w ε) (p : D.Prepared X pos S)
    (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
    (hit : A.plan.Hits G sel) (tree : G.Tree)
    (up : ∀ c i, (sheet P (A.plan.roof A.plates.special (chosen sel i))).atPt
      (F c (τ c)).D ≠ 0)
    (sk : ∀ c f, c ≠ f → Skew (F c (τ c)) (F f (τ f)) ∨ Skew (F f (τ f)) (F c (τ c))) :
    D.Deck X pos δ S h ν depth d r τ (panels z.slots z.pr o z.lr depth τ) := by
  let B := panels z.slots z.pr o z.lr depth τ
  have v : A.plan.Decked A.plates.special sel S.order P B :=
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,
      fun c => deck_internal z.slots z.pr o c (τ c),
      panels_short z.slots z.pr o z.lr p z.pd z.ld (τ := τ),
      panels_good z.slots z.pr o z.lr p z.pd z.ld (τ := τ),up,sk,o.orient,o.triangles⟩
  have a : D.Attached X pos δ h r d P := D.peak_attached X pos δ h r d _ _
  have e : Levels P B D.H (D.upperLine h r) := panels_levels z.slots z.pr o z.lr z.tiny
  have wtest := peak_test sel (g.rising k).1 z.slots o
  exact ⟨panels_rim z.slots z.pr o z.lr,a,e,v,
    fun c => deck_raised z.slots z.pr o c (τ c),wtest,
    a.complete_core g k u z.slots z.pr (z.toStaged.cluster g k u z.slots z.pr)
      e v o wtest z.bent hit tree⟩

set_option maxHeartbeats 800000 in
theorem TwinRoof.paired
    (a : D.TwinRoof X pos δ S s h ν depth d r h' ν' depth' d' r' n)
    (agree : Agrees s (3000000*(n+1))) (z : D.SetUp X pos S h ν depth d r)
    (g : D.Built X pos δ w ε)
    (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
    (k' : D.Aligned X pos ε d') (u' : A.Upright (X d') (pos d') (δ d') w)
    (hit : A.plan.Hits G sel) (tree : G.Tree) :
    ∃ τ C C', D.Deck X pos δ S h ν depth d r τ C ∧
      D.Deck X pos δ S h' ν' depth' d' r' τ C' ∧
      A.plan.Overlay A.plates.special (D.low X pos d') (D.centers X pos S ν' d')
        (D.lifted X pos h' r' d') (D.dips X pos S h' ν' d' r') (δ d')
        (D.platform X pos δ S h' ν' d' r') := by
  have z' := a.setUp agree z
  have o := z.toStaged.overlay g k u z.slots
  have o' := z'.toStaged.overlay g k' u' z'.slots
  obtain ⟨t,up,sk⟩ := deck_grid z.slots z.pr o
  refine ⟨t,_,_,g.deck_at z o a.prepared k u hit tree up sk,
    g.deck_at z' o' a.prepared k' u' hit tree ?_ ?_,o'⟩
  · intro c i
    let l := A.plan.roof A.plates.special (chosen sel i)
    have tw (y) := (a.platform y).mono (by omega : 1100*(n+1) ≤ 8000*(n+1))
    have f := a.frame z.slots z.pr o z'.slots z'.pr o' c (t c)
    exact (((tw (.inr l.a)).plane (tw (.inr l.b)) (tw l.c) f.top).ne
      (Twin.zero 0) agree (by omega)).mp (up c i)
  intro c f e
  have h (i) := a.frame z.slots z.pr o z'.slots z'.pr o' i (t i)
  exact (sk c f e).imp ((h c).skew (h f) agree (by omega)) ((h f).skew (h c) agree (by omega))

end VertexDecision.Cap.Pins.Parameters
