import VertexDecision.UniversalWideTimeExpansion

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

variable {V F D : A → Type} {e : ∀ x, Expansion (V x) (F x) (D x)}

theorem verticesT (h : Fast w fun x => packed (e x)) :
    Rows w (fun x => vertices (e x)) (fun x => vertexKey (e x)) := by
  have t : Rows w (fun x => (e x).disks) (fun x => patchCode ∘ (e x).get) :=
    right (right h)
  apply extendT (left h) t
  intro B v j i _ k
  exact dotsT (p:=fun y => (e (j y)).get (i y)) k

theorem facetsT (h : Fast w fun x => packed (e x)) (a : ∀ x, Full (e x)) :
    Rows w (fun x => facets (e x)) (fun x => faceKey (e x)) := by
  have t : Rows w (fun x => (e x).disks) (fun x => patchCode ∘ (e x).get) :=
    right (right h)
  have r : Rows w (fun x => (e x).faces) (fun x => coreKey (e x)) := left (right h)
  refine extendT ?_ t ?_
  · exact r.change fun x => by simp only [show coreKey (e x) = _ from funext (coreKey_eq (e x))]
  intro B v j i _ k
  exact (panelsT (p:=fun y => (e (j y)).get (i y)) k).change fun y =>
    congrArg encodeList (congrArg (List.map · _) (funext (piece_eq (a (j y)) (i y))))

theorem extensionT [∀ x, DecidableEq (V x)] [∀ x, DecidableEq (D x)]
    (h : Fast w fun x => packed (e x)) (a : ∀ x, Full (e x)) :
    Fast w fun x => Binary.table (extension (e x)) :=
  printTable (p:=fun x => coord (e x)) (row:=fun x => cornerList (e x))
    (facetsT h a) (verticesT h) (fun x => Print.xyzInj.comp (a x).distinct)
    (fun x => vertices_all (a x))
    (fun _ _ _ u => Print.fromCode u) (fun _ _ _ u => u)

theorem extendMachine [∀ x, DecidableEq (V x)] [∀ x, DecidableEq (D x)]
    (a : ∀ x, Full (e x)) :
    ∃ (M : Machine) (d j : ℕ), ∀ y : Word, ∃ t tape,
      t ≤ powerBound d j y.length ∧ runInput M t y = some (true,tape) ∧
      ∀ x, y = packed (e x) → tape.output = Binary.table (extension (e x)) :=
  singleTape (extensionT (Fast.self _) a)


end VertexDecision.Universal.WideTime
