import VertexDecision.SlotPart

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Slice

variable {V T P : Type} (L : Outline V T P) (special : P) (low : V → V2)
variable (h : Side T → V2) (mouth : Bool → P → Bool → V2) (z : Bool × P → V2)

def embedAtom : Atom V T → Corner V T P := Sum.map id hub

theorem projectAtom :
    (placeAt low h mouth z : Corner V T P → V2) ∘ embedAtom = lay low h := by
  funext i
  cases i <;> rfl

def oldCell (S : Set (Atom V T)) := ∃ s i, S = L.flippedCell s i

def replaced (w : Option P) := L.arm (L.wall w)

def inWall (S : Set (Corner V T P)) (w : Option P) :=
  Part (lay low h) (placeAt low h mouth z) embedAtom
    (L.footAtom (L.wall w)) (L.footAtom (turn (L.wall w))) (highAtom V (L.wall w))
    (samples special mouth w) S

structure Court : Prop where
  ring : L.RingPlan low h
  simple : L.Simple
  lowMesh : L.LowMesh low
  outside : L.Exterior special low mouth

variable {L special low h mouth z}
variable {Q R : Set (Atom V T)} {S W : Set (Corner V T P)} {w d : Option P}

theorem old_replaced (L : Outline V T P) (w : Option P) : L.oldCell (L.replaced w) := by
  refine ⟨L.wall w,0,?_⟩
  rw [flippedCell,ite_eq_right (by simp [swapAt,L.anchored])]
  rfl

theorem Simple.only_wall (simple : L.Simple) (r : L.oldCell Q)
    (ne : L.replaced w ≠ Q) :
    ¬(L.footAtom (L.wall w) ∈ Q ∧ L.footAtom (turn (L.wall w)) ∈ Q) := by
  obtain ⟨s,i,rfl⟩ := r
  unfold flippedCell at *
  split
  · exact mirror_one
  intro m
  obtain ⟨rfl,e⟩ := simple.exclusive m
  rw [L.anchored] at e
  rcases e with e|e <;> subst s <;> exact ne (by simp [swapAt,L.anchored,replaced,arc])

theorem Simple.replaced_inj (simple : L.Simple) : Function.Injective L.replaced := by
  intro i j e
  have h : L.footAtom (L.wall i) ∈ L.replaced j ∧ L.footAtom (turn (L.wall i)) ∈ L.replaced j := by
    rw [← e];simp [replaced,arm]
  obtain ⟨_,k⟩ := simple.exclusive (k := 0) (j := L.wall j) h
  rw [L.anchored] at k
  exact L.wall_injective (k.elim Eq.symm Eq.symm)

variable (C : L.Court special low h mouth)
local notation "Y" => lay low h
local notation "Z" => placeAt low h mouth z

namespace Court
include C

theorem orient : L.Oriented low := fun s => (Cell.Balanced.inner (C.ring.inner s)).total

theorem mesh (p : L.oldCell Q) (q : L.oldCell R) : Meet Y Q R := by
  obtain ⟨s,i,rfl⟩ := p
  obtain ⟨j,k,rfl⟩ := q
  exact C.ring.swapped C.simple C.lowMesh s j i k

theorem proper (p : L.oldCell Q) : Proper Y Q := by
  obtain ⟨s,i,rfl⟩ := p
  exact C.ring.flippedCell_proper _ _

theorem avoids {x : V2} (p : L.oldCell Q) (q : L.beyondSide special low mouth w x) :
    x ∉ convexHull ℝ (Y '' Q) := by
  have avoid (s i) : x ∉ convexHull ℝ (Y '' L.arc s i) := by
    intro k
    have near := C.ring.within (s := s) (Q := ∅)
      (by intro r;exact r (show L.base s ∈ L.block s by simp [block])) i
    exact C.outside.avoids _ _ _ q (near.within k)
  obtain ⟨s,i,rfl⟩ := p
  unfold flippedCell
  split
  · next changed =>
    intro k
    rcases (C.ring.quad changed.2).cover k with a|a
    · exact avoid s 0 a
    · apply avoid (L.mate s) 0
      simp only [arc,arm,reverse_foot changed.2,reverse_end changed.2]
      exact a
  exact avoid _ _

theorem preserved (p : L.oldCell Q) (q : L.oldCell R) :
    Meet Z (embedAtom '' Q) (embedAtom '' R) :=
  (C.mesh p q).map (projectAtom _ _ _ _)

theorem single_wall (s : L.inWall special low h mouth z S w)
    (r : L.oldCell Q) (ne : L.replaced w ≠ Q) :
    Meet Z S (embedAtom '' Q) := by
  intro x a b
  have eq : Z '' (embedAtom '' Q) = Y '' Q := by
    rw [Set.image_image]
    exact congrArg (fun y : Atom V T → V2 => y '' Q) (projectAtom low h mouth z)
  rw [eq] at b
  have pa := (Part.cover s a).resolve_right (fun t => C.avoids r t b)
  have order := C.mesh (L.old_replaced w) r
  have old := Part.only s (C.simple.only_wall r ne) a (order x pa b)
  exact order.keep (C.proper (L.old_replaced w)) (C.proper r) ne
    (projectAtom _ _ _ _) old (convexHull_mono (Set.image_mono
      (show Q ⊆ kept embedAtom Q (embedAtom '' Q) from fun i e => ⟨e,⟨i,e,rfl⟩⟩)) b)

theorem two_walls (s : L.inWall special low h mouth z S w)
    (u : L.inWall special low h mouth z W d) (ne : w ≠ d) : Meet Z S W := by
  intro x a b
  have each := Part.cover u b
  have sa := L.old_replaced w
  have sb := L.old_replaced d
  have diff := C.simple.replaced_inj.ne ne
  have pa := (Part.cover s a).resolve_right fun t =>
    each.elim (C.avoids sb t) (C.outside.pairs _ _ x ne t)
  have pb := each.resolve_right (fun t => C.avoids sa t pa)
  have order := C.mesh sa sb
  exact order.keep (C.proper sa) (C.proper sb) diff (projectAtom _ _ _ _)
    (Part.only s (C.simple.only_wall sb diff) a (order x pa pb))
    (Part.only u (C.simple.only_wall sa diff.symm) b (order.symm x pb pa))

end Court
end VertexDecision.Cap.Outline
