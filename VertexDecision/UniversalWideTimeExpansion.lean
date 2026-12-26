import VertexDecision.UniversalWideTimePatchList

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)
open Decor (Weld Sound)
open Decor.Time (BaseData Job Request)
open Printer
open VertexDecision.Universal.Lattice.Time.SourceTable (scale pos scaleT)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false



open DiskSection
open VertexMachine.Board (Small)
variable {A B : Type} {w : A → Word} {v : B → Word}

abbrev AddedV (V D : Type) := V ⊕ D × Option ShortBand.Index
abbrev AddedF (F D : Type) := F ⊕ D × ShortBand.Panel

structure Expansion (V F D : Type) where
  points : List V
  faces : List F
  disks : List D
  xyz : V → Alg.P
  row : F → List V
  get : D → Patch
  slot : D → Fin 3 → V

variable {V F D : Type} (e : Expansion V F D)

def vertices := extend e.points e.disks (Option ShortBand.Index)
def facets := extend e.faces e.disks ShortBand.Panel

def coord : AddedV V D → Alg.P
  | .inl i => e.xyz i
  | .inr (d,i) => patchPoint (e.get d) (.inr i)

def put (d : D) : ShortBand.Pt → AddedV V D
  | .inl i => .inl (e.slot d i)
  | .inr i => .inr (d,i)

def cornerList : AddedF F D → List (AddedV V D)
  | .inl f => (e.row f).map Sum.inl
  | .inr (d,p) => (ShortBand.cycle (e.get d).choice p).map (put e d)

def vertexKey := Print.xyz ∘ coord e

def faceKey (f : AddedF F D) := encodeList ((cornerList e f).map (vertexKey e))

def coreKey (f : F) := encodeList ((e.row f).map fun i => Print.xyz (e.xyz i))

def packed := pairWords (encodeList (e.points.map fun i => Print.xyz (e.xyz i)))
    (pairWords (encodeList (e.faces.map (coreKey e))) (encodeList (e.disks.map (patchCode ∘ e.get))))

def extension [DecidableEq V] [DecidableEq D] :=
  Table.write (facets e) (vertices e) (Alg.outputInt (coord e) (vertices e)) (cornerList e)

structure Full : Prop where
  covers : ∀ i, i ∈ e.points
  all : ∀ i, i ∈ e.faces
  full : ∀ i, i ∈ e.disks
  simple : e.points.Nodup
  once : e.faces.Nodup
  unique : e.disks.Nodup
  localRows : ∀ i, (e.row i).Nodup
  slots : ∀ i, Function.Injective (e.slot i)
  base : ∀ i k, e.xyz (e.slot i k) = (e.get i).root k
  distinct : Function.Injective (coord e)

variable {e}

theorem vertices_all (a : Full e) (i : AddedV V D) : i ∈ vertices e :=
  extend_all a.covers a.full i

theorem facets_all (a : Full e) (i : AddedF F D) : i ∈ facets e :=
  extend_all a.all a.full i

theorem put_inj (a : Full e) (d : D) : Function.Injective (put e d) := by
  rintro (i|i) (j|j) t <;> simp [put,(a.slots d).eq_iff] at t ⊢ <;> exact t

theorem noRepeats (a : Full e) (i : AddedF F D) : (cornerList e i).Nodup := by
  rcases i with f|⟨d,p⟩
  · exact (a.localRows f).map Sum.inl_injective
  exact (ShortBand.cycle_simple _ _).1.map (put_inj a d)

theorem coreKey_eq (e : Expansion V F D) (f : F) :
    coreKey e f = faceKey e (.inl f) := by
  rw [faceKey,cornerList,List.map_map]
  rfl

theorem piece_eq (a : Full e) (d : D) (f : ShortBand.Panel) :
    panelCode (e.get d) f = faceKey e (.inr (d,f)) := by
  rw [faceKey,cornerList,List.map_map,panelCode]
  congr 1
  apply List.map_congr_left
  rintro (i|i) _
  · exact congrArg Print.xyz (a.base d i).symm
  rfl


end VertexDecision.Universal.WideTime
