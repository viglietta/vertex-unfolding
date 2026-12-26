import VertexDecision.ProfileBatch
import VertexDecision.InitialBank
import VertexDecision.LateCourt

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

structure Centers (x : A.Tile → V2) : Prop where
  exact : ∀ t, PairQ (x t)
  generic : Function.Injective (fun t => (x t).1)
  gap : ∀ t v, (x t).1 ≠ (D.low X pos 0 v).1
  central : ∀ s, A.plan.Central (D.low X pos 0) s (x s.2)

def profile (x : A.Tile → V2) (i : Raw A.Tile A.WallIndex) (b : Bool) : Profile :=
  let c := (A.plan.roof A.plates.special i).order b
  let Y := D.collapsed X pos x
  ⟨(Y (.inr c.a)).1,(Y (.inr c.b)).1,(Y c.c).1,c.c.isLeft⟩

def coords (x : A.Tile → V2) : Set ℝ :=
  Set.range (fun t => (x t).1) ∪ Set.range (fun v => (D.low X pos 0 v).1)

theorem profile_mark (S : A.Design sel) (c : Ordinary A.WallIndex sel) (m : Row) :
    (D.focus X pos S (.inr (m,c))).1 =
      (D.profile X pos S.center c.val (S.order c)).mark (S.patch c) m := by
  rw [focus,reference_mark]
  unfold facePlan
  dsimp only

  rw [show ∀ y : V3, (xy y).1 = y.1 from fun _ => rfl,Profile.built]
  have v (i) : (D.platform X pos (fun _ => 1) S 0 0 0 0 i).1 =
      (D.collapsed X pos S.center i).1 := congrArg Prod.fst (D.collapsed_plan X pos S i)
  rw [v,v,v]
  rfl

omit [Fintype R] in
theorem old_mem (x : A.Tile → V2) (u : Old A.Tile A.WallIndex) :
    (D.oldLoc X pos x u).1 ∈ D.coords X pos x := by
  rcases u with (t|p)|p
  · exact .inl ⟨t,rfl⟩
  · exact .inr ⟨shaft A false p,rfl⟩
  exact .inr ⟨shaft A true p,rfl⟩

variable {D X pos} {x : A.Tile → V2}

theorem Centers.spread (g : D.Centers X pos x) (i : Raw A.Tile A.WallIndex) (b : Bool) :
    (D.profile X pos x i b).spread := by
  let Y := D.collapsed X pos x
  have gap (s : Side A.Tile) (u : Belt R) : (Y (.inr (hub s))).1 ≠ (Y (.inl u)).1 :=
    g.gap _ _
  have alt (s : Side A.Tile) (b : Bool) (p : A.WallIndex) (i : Fin 3) :
      (Y (.inr (slot b p i))).1 ≠ (Y (.inr (hub s))).1 := by
    cases b
    · exact (g.gap _ (shaft A false p)).symm
    exact (g.gap _ (shaft A true p)).symm
  let T := A.plan.roof A.plates.special i
  have first : (Y (.inr T.a)).1 ≠ (Y T.c).1 := by
    unfold T
    rcases i with s|s|⟨j,d,p⟩
    · exact gap _ _
    · rw [roof,Outline.joint]
      split
      · exact gap _ _
      exact gap _ _
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
    · rw [roof,notch,entryFan]
      dsimp only
      split
      · exact alt _ _ _ _
      exact gap _ _
    · exact alt _ _ _ _
    exact alt _ _ _ _
  cases b
  · exact .inl first
  exact .inr first

theorem Centers.old (g : D.Centers X pos x) (i j : Old A.Tile A.WallIndex)
    (ne : i ≠ j) (e : (D.oldLoc X pos x i).1 = (D.oldLoc X pos x j).1) :
    BySlot (A := A) (sel := sel) (.inl i) ∧ BySlot (A := A) (sel := sel) (.inl j) := by
  rcases i with (t|p)|p <;> rcases j with (u|q)|q
  · exact (ne (congrArg _ (congrArg _ (g.generic e)))).elim
  · exact (g.gap t (shaft A false q) e).elim
  · exact (g.gap t (shaft A true q) e).elim
  · exact (g.gap u (shaft A false p) e.symm).elim
  · exact ⟨⟨false,p,rfl⟩,⟨false,q,rfl⟩⟩
  · exact ⟨⟨false,p,rfl⟩,⟨true,q,rfl⟩⟩
  · exact (g.gap u (shaft A true p) e.symm).elim
  · exact ⟨⟨true,p,rfl⟩,⟨false,q,rfl⟩⟩
  exact ⟨⟨true,p,rfl⟩,⟨true,q,rfl⟩⟩

theorem Built.centers_exist {δ : ℝ → ℝ} {w : U → ℝ} {ε : ℝ} (g : D.Built X pos δ w ε) :
    ∃ x, D.Centers X pos x := by
  have o := StrictBlocks.oriented (A := A) g.limit.neat.blocks.1
  let seen (v) := (D.low X pos 0 v).1
  obtain ⟨a,_,_,none,z⟩ := centers_generic (K := ⊤) o (fun _ => ⟨trivial,trivial⟩) seen
  obtain ⟨Y,h,q,inj⟩ := Pins.rational_approx a
  have m : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ s i, (Y d s).1 ≠ seen i := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun i => ?_
    exact (h s).fst_nhds.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds (none s i))
  have f : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ s, A.plan.Central (D.low X pos 0) s (Y d s.2) :=
    eventually_all.mpr fun s => Cell.Balanced.persist (z s) tendsto_const_nhds
      tendsto_const_nhds tendsto_const_nhds (h _)
  obtain ⟨d,p,_,l,b,c⟩ := Pins.positive_rat (inj.and (m.and f))
  exact ⟨Y d,q d p,l,b,c⟩

end VertexDecision.Cap.Pins.Parameters
