import VertexDecision.UniversalTileTimeSplit

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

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
open Printer
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {h : ∀ i, 0 < u i} {n m : A → ℕ} {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
  {z : ∀ i, Distance.Block (Q i)} {e : ∀ i, Rail (u i) (h i) (Q i)}

open VertexDecision.Universal.Lattice.Time.SourceTable (grid scale big pos)
variable {a : Hinge} {b : Check} {c : Rack}

theorem certified {m n : ℕ} (Q : Fin m → Equation (Fin n))
    {u : ℤ} {L : ℚ} (h : 0 < u) (large : 10^9 ≤ u) (sub : 40000 ≤ L)
    (fa : HingeFit a) (fb : CheckFit b) (fc : RackFit c) :
    Precise (stations h Q large sub) (record Q (combine a b c) u L) := by
  intro j e
  change Fits (piece (combine a b c) u L j) (Beam.partAt large sub j e).val.rim
    (Beam.partAt large sub j e).val.origin
  rcases j with ⟨⟨⟨⟨z,i,v⟩,d,f,g⟩,r⟩,l⟩
  change v = true at r
  subst v
  change z.used (n+3*m) at f
  change Build.code Q z i = some d at g
  cases d with
  | hinge =>
    have s : i = 3 := Distance.hinge_index (Lattice.address f g) rfl
    subst i
    have t : Device.supported (Lattice.address f g) := .inl rfl
    erw [Beam.partAt,dite_eq_left t]
    exact fa h large sub z l
  | check k =>
    have t : Device.supported (Lattice.address f g) := .inr ⟨k,rfl⟩
    erw [Beam.partAt,dite_eq_left t]
    exact fb h large sub z i k l
  | bar y =>
    have t : ¬ Device.supported (Lattice.address f g) := by
      rintro (x|⟨_,x⟩) <;> contradiction
    erw [Beam.partAt,dite_eq_right t]
    exact fc (Q:=Q) h large sub ⟨z,i,y,f,g⟩ l e

theorem joint (fa : HingeFit a) (fb : CheckFit b) (fc : RackFit c) : Correct (combine a b c) :=
  fun x => certified (grid x).equations (pos x) (big x) (ample x) fa fb fc

theorem jointMachine (ta : HingeTime a) (tb : CheckTime b) (tc : RackTime c)
    (fa : HingeFit a) (fb : CheckFit b) (fc : RackFit c) :
    ∃ (M : Machine) (d j : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound d j x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (product (combine a b c) x).output ∧
      (product (combine a b c) x).agrees (Manufacture.assembly x) :=
  print (jointT ta tb tc) (joint fa fb fc)

end VertexDecision.Universal.TileTime
