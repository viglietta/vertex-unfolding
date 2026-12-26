import VertexDecision.SlotFamily

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Slice Yard WallLine Filter _root_.Topology
open Plates hiding ground low
open scoped Classical

variable {U K R : Type} (A : Pins U K R)
variable (X : A.Bottom → V2) (pos : A.Bottom → V3) (Y : Belt R → V2)
variable (H : ℝ) (α : Belt R → ℝ) (h r : ℝ)

def placed : A.Yard → V2
  | .inl b => X b
  | .inr (.inl v) => Y v
  | .inr (.inr (v,b,i)) => (A.fence X pos Y H v).plan (slotPoint b i (α v) h r)

def correct (v : Belt R) :=
  let C := A.fence X pos Y H v
  let a := X (A.plates.ground v)
  let b := X (A.plates.ground (A.plates.march v))
  let u := (pos (A.plates.ground v)).2.2
  let t := (pos (A.plates.ground (A.plates.march v))).2.2
  Mounted C a b u t ∧ Inside (C.chart a u) (α v) ∧
    2*|1-(C.chart b t).1| < α v * (C.H-t)

variable {A X pos Y H α h r}

theorem sides (m : ∀ v, A.correct X pos Y H α v) (s : ∀ v, Small (α v) h r)
    (v : Belt R) :
    let a := X (A.plates.ground v)
    let b := X (A.plates.ground (A.plates.march v))
    (0 < Cell.turn a (Y v) (Y (A.plates.march v))) ∧
    (Cell.turn b (Y (A.plates.march v)) (Y v) < 0) ∧
    ∀ e i, 0 < Cell.turn a (Y v) (A.placed X pos Y H α h r (extra A v e i)) ∧
      Cell.turn b (Y (A.plates.march v)) (A.placed X pos Y H α h r (extra A v e i)) < 0 := by
  obtain ⟨g,l,k⟩ := m v
  exact ⟨(g.starts l (s v) false false).1,(g.ends k (s v) false false).1,
    fun e i => ⟨(g.starts l (s v) e i).2,(g.ends k (s v) e i).2⟩⟩

theorem rays (m : ∀ v, A.correct X pos Y H α v) (s : ∀ v, Small (α v) h r)
    (v : Belt R) (e : v.2 ≠ 0) :
    A.turnAround (A.placed X pos Y H α h r) (A.plates.ground v) (onBelt v) (A.panel v) := by
  have l := sides m s v
  have g : A.plates.ground (A.plates.march v) = A.plates.ground v :=
    (not_not.mp (fun t => e ((A.plates.phase v).mp t))).symm
  rw [g] at l
  unfold turnAround
  rw [A.plates.low_belt,A.plates.next_belt]
  refine ⟨l.1,?_,?_⟩
  · rintro z (rfl|rfl|rfl|rfl|⟨b,i,rfl⟩)
    · exact ⟨(Slice.start _ _).ge,fun _ => .inl rfl⟩
    · rw [g]
      exact ⟨(Slice.start _ _).ge,fun _ => .inl rfl⟩
    · exact ⟨(Slice.finish _ _).ge,fun _ => .inr rfl⟩
    · exact ⟨l.1.le,fun k => (l.1.ne' k).elim⟩
    · exact ⟨(l.2.2 b i).1.le,fun k => ((l.2.2 b i).1.ne' k).elim⟩
  · rintro z (rfl|rfl|rfl|rfl|⟨b,i,rfl⟩)
    · rw [Slice.reverse,Slice.start,neg_zero]
      exact ⟨le_rfl,fun _ => .inl rfl⟩
    · rw [g,Slice.reverse,Slice.start,neg_zero]
      exact ⟨le_rfl,fun _ => .inl rfl⟩
    · exact ⟨l.1.le,fun k => (l.1.ne' k).elim⟩
    · exact ⟨(Slice.finish _ _).ge,fun _ => .inr rfl⟩
    · rw [Slice.reverse]
      have q := neg_pos.mpr (l.2.2 b i).2
      exact ⟨q.le,fun k => (q.ne' k).elim⟩

theorem rails {ε : ℝ} (g : A.Drawing X) (n : A.Neat X Y ε)
    (m : ∀ v, A.correct X pos Y H α v) (s : ∀ v, Small (α v) h r) (p : 0 < r)
    (u : A.Safe (A.placed X pos Y H α h r)) :
    A.Rails (A.placed X pos Y H α h r) := by
  refine ⟨g.apart,u.2,?_,?_,?_,fun x => n.around (x,5) _ rfl,rays m s,n.blocks.1⟩
  · intro x z t
    let C := A.fence X pos Y H (x,0)
    let a := A.site X x
    let b := A.site X (A.along x)
    let f := (pos (A.point x)).2.2
    let k := (pos (A.point (A.along x))).2.2
    obtain ⟨a0,l,q⟩ := m (x,0)
    have f0 : Mounted C a b f k := a0
    have ne : C.chart a f ≠ C.chart b k := fun e =>
      g.apart x (f0.fromA.symm.trans ((congrArg C.plan e).trans f0.fromB))
    have chk := (f0.chain l q (s _) p).lower ne
    have good (y : V2) (d : 0 < Cell.turn (C.chart b k) (C.chart a f) y) :
        Cell.turn a b (C.plan y) < 0 := by
      have sign := C.signs (C.chart b k) (C.chart a f) y
      rw [f0.fromA,f0.fromB] at sign
      have h' : 0 < Cell.turn b a (C.plan y) := sign.symm ▸ mul_pos f0.positive d
      rw [← Cell.rotate,Slice.reverse,neg_lt_zero,Cell.rotate]
      exact h'
    rcases t with rfl|rfl|⟨j,i,rfl⟩
    · have e := good _ chk.1
      rw [C.home] at e
      exact e
    · have e := good _ chk.2.1
      rw [C.away] at e
      exact e
    · exact good _ (chk.2.2 _ ((s (x,0)).shifts j i))
  · rintro x z (rfl|rfl|⟨b,i,rfl⟩) e
    · exact (e rfl).elim
    · exact (sides m s (x,0)).1
    · exact ((sides m s (x,0)).2.2 b i).1
  · rintro x z (rfl|rfl|⟨b,i,rfl⟩) e
    · rw [Cell.rotate,Slice.reverse,neg_pos]
      exact (sides m s (x,0)).2.1
    · exact (e rfl).elim
    · rw [Cell.rotate,Slice.reverse,neg_pos]
      exact ((sides m s (x,0)).2.2 b i).2

end VertexDecision.Cap.Pins
