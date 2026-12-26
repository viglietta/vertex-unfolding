import VertexDecision.PeakPosition

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {δ : ℝ → ℝ}
variable {h r d : ℝ} {u : Side A.Tile → V2} {N : Bool × A.WallIndex → V2}
variable {T : A.Tile} (sel : Nonroot T → Fin 3)
variable (rise : D.rises X pos d) (s : ∀ j, Small (D.rate j) h r)
variable (o : A.plan.Overlay A.plates.special (D.low X pos d) u (D.lifted X pos h r d) N (δ d)
  (D.peakPos X pos δ h r d u N))

theorem peak_top (rise : D.rises X pos d) (j : Option A.WallIndex) (i)
    (m : A.plan.top A.plates.special sel j (retain sel i)) :
    ((D.frame X pos d j).level (δ d)).atPt (D.peakPos X pos δ h r d u N i) = 0 := by
  let C := D.frame X pos d j
  rcases m with a|a|⟨b,p,k,w,ne,e⟩
  · obtain rfl := retain_inj sel a
    change (C.level _).atPt (realize _ C.H (D.low X pos d (A.plan.base (A.plan.wall j)))) = _
    rw [← rise.start j]
    simp only [C,WallLine.Frame.level_move,Slice.start,sub_self,mul_zero,add_zero]
  · have e := a.trans (A.plan.ridge_end sel j).symm
    obtain rfl := retain_inj sel e
    change (C.level _).atPt (realize _ C.H (D.low X pos d (A.plan.base (turn (A.plan.wall j))))) = _
    rw [← rise.finish j]
    simp only [C,WallLine.Frame.level_move,Slice.finish,sub_self,mul_zero,add_zero]
  · have t := retain_inj sel e
    change i = Cap.S b p k at t
    subst i
    obtain ⟨m,rfl⟩ := (by decide : ∀ k : Fin 3, k ≠ 1 → ∃ m : Bool, k = if m then 2 else 0) k ne
    rw [D.peak_post,w]
    exact (D.frame X pos d j).zero_level _ _

include rise s o

theorem peak_test (j : Option A.WallIndex) :
    A.plan.WallTest A.plates.special sel (D.peakPos X pos δ h r d u N) j
      ((D.frame X pos d j).level (δ d)) := by
  let C := D.frame X pos d j
  let M := D.lifted X pos h r d
  let Z := D.upperLine h r
  let f (x : V2) := Cell.turn C.p C.q x + C.angle*(Z-C.H)
  have step : Slice.Flat f := by
    intro x y a b e
    unfold f
    rw [Slice.through C.p C.q x y a b e]
    linear_combination -(C.angle*(Z-C.H))*e
  have rise' : 0 < C.angle := rise.positive j
  have top : 0 < f (u (A.plan.wall j)) := by
    have up := (rise.hub o.court.ring.toHubs j).1
    rw [Cell.rotate] at up
    exact add_pos up (mul_pos rise' (sub_pos.mpr (line_lt s)))
  have pos (b p) (eq : host A.plates.special b p = j) (i : Bool) : 0 ≤ f (M b p i) := by
    let t := slotPoint b i (D.rate j) h r
    have m : M b p i = C.plan t := by simp only [M,lifted,mouthAt,eq];rfl
    have e := (edge_range s b p i).2
    unfold edgeZ at e
    rw [eq] at e
    change C.H - t.2 ≤ Z at e
    rw [m]
    unfold f
    rw [C.read,← mul_add]
    exact mul_nonneg rise'.le (by linarith only [e])
  refine ⟨mul_pos o.positive rise',peak_top sel rise j,?_,?_⟩
  · change (C.level _).atPt (realize _ Z (u (A.plan.wall j))) > 0
    rw [C.level_move]
    exact mul_pos o.positive top
  · intro b p eq
    have inside := (o.streets.notch b p).inside
    unfold wallHub at inside
    rw [eq] at inside
    rw [D.peak_slot,WallLine.Frame.level_move]
    exact mul_pos o.positive (lens step inside (pos b p eq false) (pos b p eq true)
      top.le (.inr (.inr top)))

end VertexDecision.Cap.Pins.Parameters
