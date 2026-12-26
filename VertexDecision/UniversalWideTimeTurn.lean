import VertexDecision.UniversalWideTimePins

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



open VertexMachine.Param (Names named Maps PinsTime)
open VertexMachine.Board (Given)
variable {A B : Type} {w : A → Word} {v : B → Word} {s : A → Folio}

open Lock.Plate (Along StrictSide Perimeter Corner)

def roll (l : List P2) := l.tail ++ l.take 1

theorem roll_length (l : List P2) : (roll l).length = l.length := by
  cases l <;> simp [roll]

def ahead (l : List P2) (p : P2) (e : p ∈ l) : P2 :=
  (roll l)[l.idxOf p]'(by rw [roll_length]; exact List.idxOf_lt_length_of_mem e)

theorem ahead_mem {l : List P2} {p : P2} (e : p ∈ l) : ahead l p e ∈ l := by
  have h : ahead l p e ∈ roll l := List.getElem_mem _
  cases l with
  | nil => contradiction
  | cons a l => simpa [roll,or_comm] using h

theorem walk {R : V2 → V2 → Prop} {p a z : P2} {l : List P2}
    (d : Along R (real2 a) ((l ++ [z]).map real2)) (g : p ∈ a :: l)
    (b : (a :: l).idxOf p < (l ++ [z]).length) :
    R (real2 p) (real2 ((l ++ [z])[(a :: l).idxOf p])) := by
  induction l generalizing a with
  | nil =>
    obtain rfl : p = a := by simpa using g
    simpa [List.idxOf_cons] using d.1
  | cons y l ih =>
    by_cases e : p = a
    · subst p
      simpa [List.idxOf_cons] using d.1
    have m : p ∈ y :: l := (List.mem_cons.mp g).resolve_left e
    have k : (a :: y :: l).idxOf p = (y :: l).idxOf p + 1 := by
      simp [List.idxOf_cons,Ne.symm e]
    have t : (y :: l).idxOf p < (l ++ [z]).length := by
      simpa only [List.length_append,List.length_cons,List.length_nil] using
        List.idxOf_lt_length_of_mem m
    simpa only [List.cons_append,k,List.getElem_cons_succ] using ih d.2 m t

theorem strict {l : List P2} (h : Perimeter (l.map real2)) {p : P2} (e : p ∈ l) :
    StrictSide (Lock.Plate.corners (l.map real2)) (real2 p) (real2 (ahead l p e)) := by
  cases l with
  | nil => contradiction
  | cons a l =>
    obtain ⟨x,head,t⟩ := h.circuit
    obtain rfl : x = real2 a := by simpa using head.symm
    have b : (a :: l).idxOf p < (l ++ [a]).length := by
      simpa only [List.length_append,List.length_cons,List.length_nil] using
        List.idxOf_lt_length_of_mem e
    apply walk _ e b
    simpa [Lock.Plate.Trail] using t

theorem successor_eq (s : Folio) (i : s.req.job.Post) (z : Corner (s.kit.list i)) :
    ahead (points s i) (actual s i z) (inhabits s i z).choose_spec.1 =
      actual s i ((s.kit.ring i).around z) := by
  let p := actual s i z
  have hp : p ∈ points s i := (inhabits s i z).choose_spec.1
  have f : (points s i).map real2 = s.kit.list i := s.ok.2.1 i
  have d : Perimeter ((points s i).map real2) := by rw [f]; exact s.kit.ring i
  have k := strict d hp
  have y := List.mem_map_of_mem (f:=real2) (ahead_mem hp)
  rw [f] at k y
  rw [show real2 p = z.val from actual_eq s i z] at k
  apply real_inj
  rw [actual_eq]
  exact (congrArg Subtype.val ((s.kit.ring i).follows z ⟨_,y⟩ k)).symm

end VertexDecision.Universal.WideTime
