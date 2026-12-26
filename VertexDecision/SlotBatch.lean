import VertexDecision.SlotRadius

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Plane Cell WallLine Filter _root_.Topology
open scoped Classical

variable {V T P : Type} (L : Outline V T P) (special : P) (low : V → V2)
variable (C : Option P → Frame) (α : Option P → ℝ) (h r : ℝ)

def mouthAt (b : Bool) (p : P) (i : Bool) :=
  let w := host special b p
  (C w).plan (slotPoint b i (α w) h r)

structure Rising (a : Option P → V2) (z : Option P → ℝ) : Prop where
  start : ∀ w, (C w).p = low (L.base (L.wall w))
  finish : ∀ w, (C w).q = low (L.base (turn (L.wall w)))
  mount : ∀ w, Mounted (C w) (a w) (a (L.succ w)) (z w) (z (L.succ w))
  inward : ∀ w, Inside ((C w).chart (a w) (z w)) (α w)
  out : ∀ w, 2*|1-((C w).chart (a (L.succ w)) (z (L.succ w))).1| <
    α w * ((C w).H-z (L.succ w))

variable {L low C α h r} {a : Option P → V2} {z : Option P → ℝ}
variable (g : L.Rising low C α a z)
namespace Rising
include g

theorem positive (w : Option P) : (C w).Good := (g.mount w).positive

theorem narrow (s : ∀ w, Small (α w) h r) :
    L.Spread special low (mouthAt special C α h r) := by
  intro w
  let u := low (L.base (L.wall w))
  let n : V2 := (-(u-a w).2,(u-a w).1)
  have t (x : V2) : dot2 n (x-u) = Cell.turn (a w) u x := by
    simp [n,dot2,Cell.turn,det]; ring
  have pos := (g.mount w).starts (g.inward w) (s w)
  refine ⟨n,?_,?_,?_⟩
  · rw [t,show u = (C w).p from (g.start w).symm,← g.finish]
    exact (pos false false).1
  · intro b p i eq
    simp only [mouthAt,eq]
    rw [t,show u = (C w).p from (g.start w).symm]
    exact (pos b i).2
  · intro j eq
    have q : u = (C j).q := by rw [g.finish,L.follow,eq]
    have neg := (g.mount j).ends (g.out j) (s j)
    rw [eq] at neg
    constructor
    · rw [t,q,← g.start]
      exact (neg false false).1
    · intro b p i e
      simp only [mouthAt,e]
      rw [t,q]
      exact (neg b i).2

theorem exterior (s : ∀ w, Small (α w) h r) (b : Bool) (p : P) (i : Bool) :
    let w := host special b p
    Cell.turn (L.atLow low (L.wall w)) (L.atLow low (turn (L.wall w)))
      (mouthAt special C α h r b p i) < 0 := by
  intro w
  unfold atLow
  rw [← g.start,← g.finish]
  exact (g.positive w).outside (s w) b i

theorem limits (b : Bool) (p : P) (i : Bool) :
    let w := host special b p
    Tendsto (fun h => mouthAt special C α h r b p i) (𝓝 0)
      (𝓝 (if b then low (L.base (turn (L.wall w))) else low (L.base (L.wall w)))) := by
  intro w
  rw [← g.start,← g.finish]
  exact (C w).slot_limit b i (α w) r

variable {u : Side T → V2}

theorem hub (t : L.Hubs low u) (w : Option P) :
    Faces (C w).p (C w).q (u (L.wall w)) := by
  rw [g.start,g.finish]
  exact (t.inner _).1

theorem slot_turn (s : ∀ w, Small (α w) h r) (t : L.Hubs low u) (b : Bool) (p : P) :
    0 < Cell.turn (mouthAt special C α h r b p false) (mouthAt special C α h r b p true)
      (L.wallHub special u b p) := by
  let w := host special b p
  exact (g.positive w).middle (g.hub t w) (s w) ((s w).ordered b)

theorem slotted (s : ∀ w, Small (α w) h r) (t : L.Hubs low u)
    {N : Bool × P → V2}
    (f : ∀ b p, Cell.Fan (N (b,p)) (mouthAt special C α h r b p false)
      (mouthAt special C α h r b p true) (L.wallHub special u b p)) :
    L.Slotted special low u (mouthAt special C α h r) N := by
  refine ⟨t,fun b p => ?_,fun b p => ?_,fun p e => ?_,f⟩
  · unfold atLow
    rw [← g.start]
    exact (g.positive _).enter (g.hub t _) (s _) b false
  · unfold atLow
    rw [← g.finish]
    exact (g.positive _).leave (g.hub t _) (s _) b true
  · simpa [host,e,mouthAt,wallHub] using
      (g.positive (some p)).middle (g.hub t _) (s _) (s _).middle

end Rising

end VertexDecision.Cap.Outline
