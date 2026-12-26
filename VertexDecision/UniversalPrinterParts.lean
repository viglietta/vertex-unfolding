import VertexDecision.UniversalPrinterFrame

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board
open VertexDecision.Scan

namespace VertexDecision.Universal.Printer
open VertexDecision.Universal.Lattice Lattice.Time Trace Trace.Build Wire
open VertexDecision.Array (Equation)
noncomputable section
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {hu : ∀ x, 0 < u x} {i j n m : A → ℕ} {x y : A → XY}
  {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

theorem labelInj {I : Type} [Fintype I] : Function.Injective (Time.label (I:=I)) := by
  intro a b e
  apply (Fintype.equivFin I).injective
  apply Fin.ext
  have h := read_eq ((Fintype.equivFin I) a).val []
  unfold Time.label at e
  rw [e,read_eq] at h
  exact (congrArg Prod.fst h).symm

section
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)}

def partName : Lattice.Parts Q → Word := sigma tapName fun _ => Time.label

theorem partInj : Function.Injective (partName (Q:=Q)) :=
  sigma_inj (subtype_inj tap_inj) (fun _ => labelInj)

def partList (Q : Fin m → Equation (Fin n)) : Listing (Lattice.Parts Q) :=
  (activeList Q).sigma fun p => ⟨faces (StationPart p),fun i => by simp [faces]⟩

def sortedParts (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    PrintOrder (layoutData u hu Q) where
  name := partName
  inj := partInj
  ids := (partList Q).unique
  complete := fullPerm _
  pins := (activeList Q).unique.flatMap (pinset u hu)
  pin_eq := (fullPerm (activeList Q)).flatMap_right (pinset u hu)
  welds := (activeList Q).unique.flatMap (seamset u hu)
  weld_eq := (fullPerm (activeList Q)).flatMap_right (seamset u hu)

end

variable {p : ∀ i, Address (Q i)}

theorem blockT (hu : ∀ i, 0 < u i) (h : Zval w u) (a : Fast w fun i => tapName (p i)) :
    Fast w fun i => encode (blockAt (u i) (hu i) (p i)) :=
  right (entryT (p:=fun i => (p i).val) hu h a)

theorem partCornersT (z : EquationTime w Q) (hu : ∀ i, 0 < u i) (h : Zval w u) :
    Rows w (fun i => (partList (Q i)).unique)
      (fun i => cornersWord partName (layoutData (u i) (hu i) (Q i))) := by
  have all : Rows w (fun i => (partList (Q i)).data)
      (fun i => cornersWord partName (layoutData (u i) (hu i) (Q i))) := by
    apply Source.bind (f:=fun i p => (faces (StationPart p)).map (Sigma.mk p)) (activeT z)
    intro B a j p e b
    have rows : Rows a (fun k => faces (StationPart (p k)))
        (fun k => cornersWord Time.label (blockAt (u (j k)) (hu (j k)) (p k)).data) :=
      left (blockT (fun k => hu (j k)) (h.via j e) b)
    apply Rows.map (f:=fun k => Sigma.mk (p k)) rows
    intro C d r t y q
    exact ((b.via r y).pair (left q)).pair (right q)
  apply Rows.dedup all
  exact fun i _ _ a => partInj (pair_eq.mp a).1

theorem pinsetT (hu : ∀ i, 0 < u i) (h : Zval w u) (a : Fast w fun i => tapName (p i)) :
    Rows w (fun i => pinset (u i) (hu i) (p i)) (fun _ => pinWord partName) := by
  have rows : Rows w (fun i => (blockAt (u i) (hu i) (p i)).data.pins)
      (fun _ => pinWord Time.label) := left (right (blockT hu h a))
  apply Rows.map (f:=fun i => Pin.map (insertAt (p i))) rows
  intro B b j q e t
  have r := a.via j e
  exact ((r.pair (left (left t))).pair (r.pair (right (left t)))).pair (right t)

theorem seamsetT (hu : ∀ i, 0 < u i) (h : Zval w u) (a : Fast w fun i => tapName (p i)) :
    Rows w (fun i => seamset (u i) (hu i) (p i)) (fun _ => weldWord partName) := by
  have rows : Rows w (fun i => (blockAt (u i) (hu i) (p i)).data.welds)
      (fun _ => weldWord Time.label) := left (right (right (blockT hu h a)))
  apply Rows.map (f:=fun i q => (insertAt (p i) q.1,insertAt (p i) q.2)) rows
  intro B b j q e t
  have r := a.via j e
  exact (r.pair (left t)).pair (r.pair (right t))

theorem sortedT (z : EquationTime w Q) (hu : ∀ i, 0 < u i) (h : Zval w u) :
    Fast w fun i => (sortedParts (u i) (hu i) (Q i)).output := by
  have l := listOnce (activeT z) (fun _ => subtype_inj tap_inj)
  have p : Rows w (fun i => (sortedParts (u i) (hu i) (Q i)).pins)
      (fun _ => pinWord partName) :=
    Source.bind (f:=fun i => pinset (u i) (hu i)) l
      (fun j _ e a => pinsetT (fun k => hu (j k)) (h.via j e) a)
  have t : Rows w (fun i => (sortedParts (u i) (hu i) (Q i)).welds)
      (fun _ => weldWord partName) :=
    Source.bind (f:=fun i => seamset (u i) (hu i)) l
      (fun j _ e a => seamsetT (fun k => hu (j k)) (h.via j e) a)
  exact (partCornersT z hu h).pair (p.pair t)

end
end VertexDecision.Universal.Printer
