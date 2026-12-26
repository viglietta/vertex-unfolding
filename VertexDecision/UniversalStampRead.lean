import VertexDecision.UniversalStampAxis
import VertexDecision.UniversalRunVerified
import VertexMachine.BoardPieces

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Stamp
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open VertexDecision.Universal.Lattice.Time (Point neg)
open VertexMachine.Board (Small)
open Param (constant negQ)
variable {A B : Type} {w : A → Word} {v : B → Word}
   {xs : A → List XY} {s : A → Bool} {L : A → ℚ} {x : A → XY}

abbrev Corners (w : A → Word) (xs : A → List XY) := Rows w xs (fun _ => pointCode)

theorem decode (a : Fast w fun i => pointCode (x i)) : Point w x :=
  ⟨readZ (whole (left a)),readZ (whole (right a))⟩

theorem int_inj : Function.Injective Binary.integer := by
  intro x y e
  have a := Binary.int_ok x []
  rw [e,Binary.int_ok] at a
  exact (congrArg Prod.fst (Option.some.inj a)).symm

theorem point_inj : Function.Injective pointCode :=
  prod_inj int_inj int_inj

theorem records (l : List XY) :
    (if (rep l.length).headD false then firstWord (encodeList (l.map pointCode))
      else pointCode 0) = pointCode (l.headD 0) ∧
    (if (rep l.length).headD false then secondWord (encodeList (l.map pointCode))
      else []) = encodeList (l.tail.map pointCode) := by
  cases l with
  | nil => exact ⟨rfl,rfl⟩
  | cons => simp [rep,List.replicate_succ,encodeList]

theorem firstT (a : Corners w xs) :
    Fast w fun i => pointCode ((xs i).headD 0) := by
  refine ((Rows.size a).sign.branch (a.call firstWord_polyTime) (Fast.const (pointCode 0))).change
    fun i => ?_
  exact (records _).1

theorem skipT (a : Corners w xs) : Corners w fun i => (xs i).tail := by
  refine ((Rows.size a).sign.branch (a.call secondWord_polyTime) (Fast.const [])).change
    fun i => ?_
  exact (records _).2

theorem directionT {z : A → ℤ} (a : Zval w z) : Small w fun i => dir (z i) := by
  have n : Bit w fun i => decide (z i < 0) := (emitInt a).sign
  have p : Bit w fun i => decide (-(z i) < 0) := (emitInt (neg a)).sign
  refine (Small.branch n (Small.const (-1:ℤ))
    (Small.branch p (Small.const 1) (Small.const 0))).change fun i => ?_
  simp only [dir,decide_eq_true_eq]

theorem aimT (a : Corners w xs) : Small w fun i => aim (xs i) := by
  have d := (decode (firstT (skipT a))).sub (decode (firstT a))
  exact (directionT d.fst).prod (directionT d.snd)

theorem farT (a : Corners w xs) (p : Fast w fun i => pointCode (x i)) :
    Bit w fun i => decide (x i = (xs i).tail.headD 0) :=
  (p.eq (firstT (skipT a))).change fun i => by simp [point_inj.eq_iff]

end VertexDecision.Universal.Stamp
