import VertexDecision.TopBounds

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Patch Separation Slice
open Flare.Sections (Form)
open scoped Classical

variable {V T P : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable {order : Ordinary P sel → Bool} {v : Corner V T P → V3} {R : Cladding P sel}
variable {low : V → V2} {u : Side T → V2} {mouth : Bool → P → Bool → V2}
variable {N : Bool × P → V2} {d H Z : ℝ} {w : Option P} {l : Form}

def horizontalAt (l : Form) (Z : ℝ) : Form := ⟨l.a,l.b,0,l.d + l.c*Z⟩

theorem lift_compare (l : Form) (Z : ℝ) (p : V3) :
    l.atPt p = (horizontalAt l Z).atPt p + l.c*(p.2.2-Z) := by
  simp [horizontalAt,Form.atPt]; ring

structure WallTest (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (v : Corner V T P → V3) (w : Option P) (l : Form) : Prop where
  rise : 0 < l.c
  seam : ∀ i, L.top special sel w (retain sel i) → l.atPt (v i) = 0
  peak : 0 < l.atPt (v (L.wallPeak w))
  notch : ∀ b p, host special b p = w → 0 < l.atPt (v (Cap.S b p 1))

theorem onStreet.contains {Q : Set (Corner V T P)} (p : L.onStreet special w Q) {x} (m : x ∈ Q) :
    L.top special sel w (retain sel x) ∨ x = L.wallPeak w ∨
    ∃ b j, host special b j = w ∧ x = Cap.S b j 1 := by
  obtain ⟨i,j,road,h⟩ := p
  have at_top (i : Stop) (e : enabled special w i) :
      L.top special sel w (retain sel (L.stop special w i)) := by
    rcases i with b|⟨b,t⟩
    · cases b
      · exact .inl rfl
      · exact .inr (.inl (L.ridge_end sel w))
    exact .inr (.inr ⟨b,w.getD special,if t then 2 else 0,e,by cases t <;> decide,rfl⟩)
  have left := at_top i road.fromOn
  have right := at_top j road.toOn
  unfold localCell at h
  split at h
  · next b c =>
    have nt : host special b (w.getD special) = w := road.fromOn
    have e : x = L.stop special w (.inr (b,false)) ∨ x = L.stop special w (.inr (c,true)) ∨
        x = L.wallPeak w ∨ x = Cap.S b (w.getD special) 1 := by
      rcases h with rfl|rfl|rfl <;>
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m <;> unfold Cap.S <;> tauto
    rcases e with rfl|rfl|rfl|rfl
    · exact .inl left
    · exact .inl right
    · exact .inr (.inl rfl)
    exact .inr (.inr ⟨b,_,nt,rfl⟩)
  · subst Q
    simp only [parent,Set.mem_insert_iff,Set.mem_singleton_iff] at m
    rcases m with rfl|rfl|rfl
    · exact .inl left
    · exact .inl right
    exact .inr (.inl rfl)

theorem WallTest.side (t : L.WallTest special sel v w l) {Q} (p : L.onStreet special w Q)
    {x} (m : x ∈ Q) :
    0 ≤ l.atPt (v x) ∧ (l.atPt (v x) = 0 → L.top special sel w (retain sel x)) := by
  rcases onStreet.contains (sel := sel) p m with top|rfl|⟨b,j,h,rfl⟩
  · exact ⟨(t.seam x top).ge,fun _ => top⟩
  · exact ⟨t.peak.le,fun e => (t.peak.ne' e).elim⟩
  exact ⟨(t.notch _ _ h).le,fun e => ((t.notch _ _ h).ne' e).elim⟩

namespace Decked
variable (g : L.Decked special sel order v R) (z : Levels v R H Z)
variable (t : L.WallTest special sel v w l)
include g z t

theorem over_side {c : Ordinary P sel} (p : L.onStreet special w (marks (L.roof special c.val))) :
    0 < l.atPt (R.frame c).D := by
  have test (i) (m : i ∈ marks (L.roof special c.val)) :
      0 ≤ (horizontalAt l Z).atPt (v i) ∧
      (0 < l.atPt (v i) → 0 < (horizontalAt l Z).atPt (v i)) := by
    have k := (t.side p m).1
    have q := mul_nonpos_of_nonneg_of_nonpos t.rise.le (sub_nonpos.mpr (z.cap i))
    have e := lift_compare l Z (v i)
    constructor <;> [skip;intro] <;> linarith
  have r : ∃ i ∈ marks (L.roof special c.val), 0 < l.atPt (v i) := by
    obtain ⟨i,u,inner⟩ := L.inner_corner special c.val
    have h := t.side p u
    refine ⟨i,u,lt_of_le_of_ne h.1 fun e => ?_⟩
    obtain ⟨j,m,y⟩ := L.top_outer special sel (h.2 e.symm)
    exact inner ((retain_inj sel y) ▸ m)
  obtain ⟨i,m,hi⟩ := r
  have k := (test i m).2 hi
  rw [← marks_order _ (order c)] at test m
  have mid : 0 < (horizontalAt l Z).atPt (R.frame c).D := by
    apply (g.inside c).2 (horizontalAt l Z) rfl
    · rw [g.first]; exact (test _ (.inl rfl)).1
    · rw [g.second]; exact (test _ (.inr (.inl rfl))).1
    · rw [g.last]; exact (test _ (.inr (.inr rfl))).1
    rw [g.first,g.second,g.last]
    change i = .inr (L.arranged special sel order c).a ∨
      i = .inr (L.arranged special sel order c).b ∨ i = (L.arranged special sel order c).c at m
    rcases m with rfl|rfl|rfl <;> tauto
  rw [lift_compare l Z]
  exact add_pos mid (mul_pos t.rise (sub_pos.mpr (z.apex c)))

theorem wall_support {f : Piece P sel} (p : L.onStreet special w (marks (L.roof special (source sel f))))
    {x} (m : L.holds special sel order f x) :
    0 ≤ l.atPt (topPos v R x) ∧ (l.atPt (topPos v R x) = 0 → L.top special sel w (.inl x)) := by
  rcases source_cases sel x with ⟨a,rfl⟩|⟨c,k,j,rfl⟩
  · rw [on_corner]
    exact t.side p (L.project special sel order m)
  have e := L.only_cell special sel order m
  rw [e] at p
  have pr := g.protect (c := c) (fun _ a => (t.side p a).1) (g.over_side z t p) k j
  exact ⟨pr.le,fun u => (pr.ne' u).elim⟩

theorem wall_hit (o : L.Overlay special low u mouth N d v) (f : Piece P sel) {x}
    (hx : Hull (L.roofFace special sel order v R f) x)
    (a : L.beyondSide special low mouth w (recover d x)) :
    ∀ y, L.holds special sel order f y →
      0 ≤ l.atPt (topPos v R y) ∧ (l.atPt (topPos v R y) = 0 → L.top special sel w (.inl y)) :=
  fun _ m => g.wall_support z t (o.forced (L.roof_carrier special _) (g.tile f) a hx) m

end Decked
end VertexDecision.Cap.Outline
