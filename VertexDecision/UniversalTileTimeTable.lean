import VertexDecision.UniversalTileTimeGap

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open scoped Classical

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q}

def Table (p : Flags) (i : Fin 4) (f b : Bool) : Prop :=
  ∃ j, Regular.axis i = Tines.ray (Regular.pose (stem p) false) j ∧
    Regular.pose i (b ^^ f) = Tines.transform (Regular.pose (stem p) false) j

theorem table {i : Fin 4} {f b : Bool} (t : ¬ simple h v) (a : Arrives v i e f) :
    Table (present h v) i f b ↔ Bough.Accept v e f b := by
  have w := Regular.setting e f b a.2
  rw [Regular.axes] at w
  unfold Bough.Accept Table
  rw [a.1,a.2,pose t,w]

theorem marked (t : ¬ simple h v) : Bough.Mark v := by
  by_contra k
  exact t (Regular.narrow h k)

def request (e : Rail u h Q) (b : Bool) : Prop :=
  ∃ z : Distance.Block Q × Bool × Fin 4, ¬ simple h z.1 ∧ Arrives z.1 z.2.2 e z.2.1 ∧
    Table (present h z.1) z.2.2 z.2.1 b

theorem requested {f b : Bool} (t : ¬ simple h v) (a : Block.cell v = socket e f) :
    request e b ↔ Bough.Accept v e f b := by
  constructor
  · rintro ⟨⟨w,g,i⟩,d,k,l⟩
    have p : Bough.Needs e (v,f) := ⟨a,marked t⟩
    have q : Bough.Needs e (w,g) := ⟨k.1,marked d⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Bough.unique p q)
    exact (table d k).mp l
  intro y
  obtain ⟨i,j⟩ := Regular.direction (Regular.adjacent e f)
  have k : Arrives v i e f := ⟨a,j⟩
  exact ⟨(v,f,i),t,k,(table t k).mpr y⟩

def set (e : Rail u h Q) (b : Bool) :=
  if request e true then true else if request e false then false else b

theorem accepted {f : Bool} (t : ¬ simple h v) (a : Block.cell v = socket e f) (b : Bool) :
    Bough.Accept v e f (set e b) := by
  rw [set,requested t a,requested t a]
  split
  · assumption
  split
  · assumption
  obtain ⟨_|_,g⟩ := Bough.orient a <;> contradiction

theorem free (l : Lattice.LeadsOf u h Q) (b : Bool) :
    set (.inr (.inr l) : Rail u h Q) b = b := by
  have n (x : Bool) : ¬ request (.inr (.inr l) : Rail u h Q) x := by
    rintro ⟨⟨v,f,i⟩,s,k,_⟩
    have a : Block.cell v = socket (.inr (.inr l) : Rail u h Q) f := k.1
    cases f
    · obtain rfl := Block.injective (show Block.cell v = Block.cell (.inr (Wire.mouth l) : Distance.Block Q) from a)
      exact Bough.end_thin l (marked s)
    rcases v with g|t
    · exact Outlet.off_grid (.inr l : Outlet.Joint u h Q) g a.symm
    exact Outlet.no_end t l a
  rw [set,ite_eq_right (n true),ite_eq_right (n false)]

end VertexDecision.Universal.TileTime
