import VertexDecision.LowChoice

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Cell Filter _root_.Topology Plates

variable {U K R : Type} (A : Pins U K R)

def crease (p q a c : V2) (u z H : ℝ) :=
  Cell.turn p q c * (H-u) - Cell.turn p q a * (H-z)

structure Folded (X : A.Bottom → V2) (pos : A.Bottom → V3) (H : ℝ) (Y : Belt R → V2) : Prop where
  join : ∀ v, Cell.turn (Y v) (Y (A.plates.march v)) (Y (A.plates.march (A.plates.march v))) ≠ 0
  base : ∀ x, crease (Y (x,0)) (Y (x,1)) (A.site X x) (A.site X (A.along (A.along x)))
    (pos (A.point x)).2.2 (pos (A.point (A.along (A.along x)))).2.2 H ≠ 0

variable {A} {X : A.Bottom → V2} {pos : A.Bottom → V3}
variable {Y : Belt R → V2} {H ε : ℝ}

theorem Folded.keep [Fintype R] {I : Type} {L : Filter I} {X' : I → A.Bottom → V2}
    {pos' : I → A.Bottom → V3} {Y' : I → Belt R → V2}
    (f : A.Folded X pos H Y) (x : ∀ b, Tendsto (fun i => X' i b) L (𝓝 (X b)))
    (p : ∀ b, Tendsto (fun i => pos' i b) L (𝓝 (pos b)))
    (y : ∀ v, Tendsto (fun i => Y' i v) L (𝓝 (Y v))) :
    ∀ᶠ i in L, A.Folded (X' i) (pos' i) H (Y' i) := by
  have ct {a b c : V2} {A B C : I → V2}
      (t : Tendsto A L (𝓝 a)) (u : Tendsto B L (𝓝 b)) (v : Tendsto C L (𝓝 c)) :
      Tendsto (fun i => Cell.turn (A i) (B i) (C i)) L (𝓝 (Cell.turn a b c)) :=
    (((u.sub t).fst_nhds).mul (v.sub t).snd_nhds).sub (((u.sub t).snd_nhds).mul (v.sub t).fst_nhds)
  have a : ∀ᶠ i in L, ∀ v, Cell.turn (Y' i v) (Y' i (A.plates.march v))
      (Y' i (A.plates.march (A.plates.march v))) ≠ 0 := by
    refine eventually_all.mpr fun v => ?_
    exact (ct (y _) (y _) (y _)).eventually_ne (f.join v)
  have b : ∀ᶠ i in L, ∀ w, crease (Y' i (w,0)) (Y' i (w,1)) (A.site (X' i) w)
      (A.site (X' i) (A.along (A.along w))) (pos' i (A.point w)).2.2
      (pos' i (A.point (A.along (A.along w)))).2.2 H ≠ 0 := by
    refine eventually_all.mpr fun w => ?_
    have k := ct (y (w,0)) (y (w,1)) (x (A.point (A.along (A.along w))))
    have m := ct (y (w,0)) (y (w,1)) (x (A.point w))
    exact ((k.mul (tendsto_const_nhds.sub (p _).snd_nhds.snd_nhds)).sub
      (m.mul (tendsto_const_nhds.sub (p _).snd_nhds.snd_nhds))).eventually_ne (f.base w)
  exact (a.and b).mono fun _ h => ⟨h.1,h.2⟩

theorem inset_formula {a b p q : V2} (d : a.1 ≠ b.1) (hp : Along a b p) (hq : Along a b q)
    (t : WallLine.Trim a b p q) :
    Cell.turn p q a = 0 ∧ ∀ c, Cell.turn p q c ≠ 0 ↔ Cell.turn a b c ≠ 0 := by
  obtain ⟨i,_,_,rfl⟩ := hp
  obtain ⟨j,_,_,rfl⟩ := hq
  have e := t.2.1
  rw [WallLine.sits d,WallLine.sits d] at e
  have k (c : V2) : Cell.turn (a+i • (b-a)) (a+j • (b-a)) c =
      (j-i)*Cell.turn a b c := by
    simp [Cell.turn,det]; ring
  exact ⟨by rw [k,Slice.start,mul_zero],
    fun c => by rw [k,mul_ne_zero_iff]; exact and_iff_right (sub_pos.mpr e).ne'⟩

theorem off_track {a b p q : V2} (h : Along a b p) (g : Cell.turn a p q ≠ 0) :
    Cell.turn a b q ≠ 0 := by
  obtain ⟨i,_,_,rfl⟩ := h
  have e : Cell.turn a (a+i • (b-a)) q = i*Cell.turn a b q := by
    simp [Cell.turn,det]; ring
  exact fun z => g (by rw [e,z,mul_zero])

theorem Neat.folded (k : A.Neat X Y ε) (g : A.Drawing X) (s : A.SpanX X)
    (h : ∀ x, Along (A.site X x) (A.site X (A.along x)) (Y (x,0)) ∧
      Along (A.site X x) (A.site X (A.along x)) (Y (x,1)))
    (big : ∀ b, (pos b).2.2 < H) : A.Folded X pos H Y := by
  have form (x) := inset_formula (s x) (h x).1 (h x).2 (k.trim x)
  have corners : A.StrictBlocks Y := k.blocks.1
  constructor
  · rintro ⟨x,i⟩
    rcases phases i with rfl|rfl|rfl|rfl
    · apply ((form x).2 _).mpr
      rw [Cell.rotate,Slice.reverse,neg_ne_zero]
      exact off_track (h x).2.reverse (k.around (x,1) _ rfl).ne'
    · exact (corners (x,1) (x,3) rfl (fun e => by cases e) (fun e => by cases e)).ne'
    · have a := corners (x,2) (A.plates.proceed (x,3)) (A.plates.loc_same (x,3)).symm
        (fun e => (by decide : (5:Fin 6) ≠ 2) (congrArg Prod.snd e))
        (fun e => (by decide : (5:Fin 6) ≠ 3) (congrArg Prod.snd e))
      change 0 < Cell.turn (Y (x,2)) (Y (x,3))
        (Y (A.plates.along (A.plates.twin x),0)) at a
      rw [A.plates.next_twin] at a
      exact a.ne'
    · rw [Cell.rotate]
      apply ((form (A.plates.hop x)).2 _).mpr
      apply off_track (h _).1
      have a := k.around (x,3) _ rfl
      change 0 < Cell.turn (X (A.plates.point (A.plates.along x))) (Y (x,3))
        (Y (A.plates.along (A.plates.twin x),0)) at a
      rw [A.plates.next_twin,← A.plates.hop_point] at a
      rw [Slice.reverse,neg_ne_zero]
      exact a.ne'
  · intro x
    unfold crease
    rw [(form x).1,zero_mul,sub_zero]
    have h := g.side x (A.along (A.along x)) ((A.stays _).trans (A.stays x)).symm
      (A.long _) (A.plates.next_ne _)
    exact mul_ne_zero (((form x).2 _).mpr h.ne') (sub_pos.mpr (big _)).ne'

end VertexDecision.Cap.Pins
