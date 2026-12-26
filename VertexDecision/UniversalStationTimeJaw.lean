import VertexDecision.UniversalStationTimeBeam

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.StationTime
open Flare Trace Trace.Build Tilt TileTime
open VertexDecision.Array (Equation)
open Param (constant negQ)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A : Type} {w : A → Word} {u : A → ℤ} {p q : A → P2}
  {d e s L : A → ℚ} {i j : A → ℕ}


def bite (up : Bool) : P2 :=
  if up then (1/2,15/8) else (1000001/1000000,23/8-1/10000000000)

def jaws (d : ℚ) (up b : Bool) :=
  if b then front d (2,15/8) (0,23/8) (-(bite up).1,(bite up).2)
  else front d (bite up) (0,23/8) (-2,15/8)

theorem jaws_eq (d : ℚ) (up b : Bool) (i : Fin 7) :
    real2 (jaws d up b i) =
      (if up then if b then Ten.End.upperR d else Ten.End.upperL d else Jaw.lower d b) i := by
  cases up <;> cases b <;> simp only [jaws,ite_true,Bool.false_eq_true,ite_false,front_eq]
    <;> simp [real2,bite,Ten.End.upperR,Ten.End.upperL,Jaw.lower,Jaw.rise,Jaw.lip,
      Ten.End.jawR,Ten.End.jawL]

theorem jawsT (a : Qval w d) (up b : Bool) (k : Fin 7) :
    ReadPoint w fun i => jaws (d i) up b k := by
  cases b
  · exact frontT a (point (bite up)) (point (0,23/8)) (point (-2,15/8)) k
  exact frontT a (point (2,15/8)) (point (0,23/8)) (point (-(bite up).1,(bite up).2)) k

def board (b : Bool) (p : P2) : P2 :=
  if b then (p.2-23/8,-p.1) else (23/8-p.2,p.1)

theorem board_eq (b : Bool) (p : P2) : real2 (board b p) = Jaw.toBoard b (real2 p) := by
  cases b <;> simp [board,Jaw.toBoard,real2]

theorem boardT (b : Bool) (r : ReadPoint w p) : ReadPoint w fun i => board b (p i) := by
  cases b
  · exact (subQ (constant (23/8)) (right r)).pair (left r)
  exact (subQ (right r) (constant (23/8))).pair (negQ (left r))

def teeth {m : ℕ} (d δ : ℚ) (up b : Bool) (t : Fin m → Ten.End.Index 7) :=
  ringAt fun i => board b (shape d δ (jaws d up b) t i)

theorem teeth_eq {m : ℕ} (d δ : ℚ) (up b : Bool) (t : Fin m → Ten.End.Index 7) :
    (teeth d δ up b t).map real2 =
      (PhysicalHinge.cycle (Ten.End.shape d δ
        (if up then if b then Ten.End.upperR d else Ten.End.upperL d else Jaw.lower d b) t)).map
        (Jaw.toBoard b) := by
  simp only [teeth,ringAt,List.map_map,Function.comp_def,board_eq,shape_eq d δ (jaws_eq d up b),
    PhysicalHinge.cycle]

theorem teethT {m : ℕ} (a : Qval w d) (c : Qval w e) (up b : Bool)
    (t : Fin m → Ten.End.Index 7) :
    Fast w fun i => UniversalRun.outline (teeth (d i) (e i) up b t) := by
  unfold teeth
  apply ringAtT
  exact fun k => boardT b (shapeT a c (f:=fun i => jaws (d i) up b) (jawsT a up b) t k)

def jaw (d δ : ℚ) (up b : Bool) :=
  if up then teeth d δ up b Ten.End.pointed
  else teeth d δ up b (if b then Ten.End.lowerR else Ten.End.lowerL)

theorem jaw_eq (d δ : ℚ) (up b : Bool) :
    (jaw d δ up b).map real2 = Brace.jaw d δ up b := by
  cases up <;> simp only [jaw,ite_true,Bool.false_eq_true,ite_false,teeth_eq,Brace.jaw,
    Jaw.upper,Jaw.outline]

theorem jawT (a : Qval w d) (c : Qval w e) (up b : Bool) :
    Fast w fun i => UniversalRun.outline (jaw (d i) (e i) up b) := by
  cases up
  · exact teethT a c false b (if b then Ten.End.lowerR else Ten.End.lowerL)
  exact teethT a c true b Ten.End.pointed

end VertexDecision.Universal.StationTime
