import VertexDecision.UniversalTileTimeMask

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

open VertexDecision.Universal.Lattice.Time.SourceTable (pos scale grid)

abbrev Scene (x : Word) := Sheet (scale x) (pos x) (grid x).equations

def roles (a : ∀ x : Word, Scene x → Bool) (x : Word) :=
  Decor.rankedRole (sourceOrder x) (a x)

theorem sourceReady : Ready id pos (fun x => (grid x).equations) := ready Source.generateT pos

theorem readAt {F : A → Type} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    {D : ∀ i, Board (F i)} {p : ∀ i, PrintOrder (D i)} {a : ∀ i, F i → Bool}
    (o : Fast w fun i => (p i).output) (g : Stamp.Bits w fun i => Decor.rankedRole (p i) (a i))
    (i : ∀ x, F x) (e : Fast w fun x => (p x).name (i x)) :
    Bit w fun x => a x (i x) := by
  have k : Ix w fun x => (p x).rank (i x) :=
    Source.index (idsT o) (fun x => (p x).inj) i e
  exact (Stamp.bitT (b:=fun x => Decor.rankedRole (p x) (a x)) g k).change fun x => by
    simp [Decor.rankedRole]

theorem readRoles {a : ∀ x : Word, Scene x → Bool} (g : Stamp.Bits id (roles a)) :
    Senses id a := by
  intro B v j i d e
  exact readAt (p:=fun x => sourceOrder (j x)) (a:=fun x => a (j x))
    (Decor.Time.originalsT.via j d) (g.via j d) i e

theorem writeRoles {a : ∀ x : Word, Scene x → Bool} (g : Senses id a) :
    Stamp.Bits id (roles a) := by
  have k := Rows.transform (idsT Decor.Time.originalsT)
    (d:=fun x i => [a x i]) fun j i t e => g j i t e
  exact k.change fun x => (Stamp.power_rows (sourceOrder x) (a x)).symm

def orient (a : ∀ x : Word, Scene x → Bool) (x : Word) := sense (a x)

theorem sourceT {a : ∀ x : Word, Scene x → Bool} (g : Stamp.Bits id (roles a)) :
    Stamp.Bits id (roles (orient a)) :=
  writeRoles (carried sourceReady (readRoles g))

theorem sourceMachine {a : ∀ x : Word, Scene x → Bool} (g : Stamp.Bits id (roles a)) :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = Stamp.items (roles (orient a) x) ∧ Compatible (orient a x) ∧
      (∀ l, orient a x (.inl (Wire.tail l)) = a x (.inl (Wire.tail l))) ∧
      (∀ i, orient a x (.inr i) = a x (.inr i)) := by
  obtain ⟨M,c,k,r⟩ := singleTape (sourceT g)
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,s,b⟩ := r x
  exact ⟨t,y,v,s,b x rfl,compatible (a x),sense_tail (a x),sense_device (a x)⟩

end VertexDecision.Universal.TileTime
