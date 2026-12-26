import VertexDecision.UniversalPrinterPins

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

section
variable {F : Type} [Fintype F]

theorem fullPerm [DecidableEq F] (q : Listing F) : q.unique.Perm (faces F) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (Finset.nodup_toList _)).mpr
  intro i
  simp [q.all]

def cornersWord (c : F → Word) (D : Board F) (i : F) := pairWords (c i) (points (D.corners i))

def weldWord (c : F → Word) (p : F × F) := pairWords (c p.1) (c p.2)

structure PrintOrder (D : Board F) where
  name : F → Word
  inj : Function.Injective name
  ids : List F
  complete : ids.Perm (faces F)
  pins : List (Pin F)
  pin_eq : pins.Perm D.pins
  welds : List (F × F)
  weld_eq : welds.Perm D.welds

def PrintOrder.output {D : Board F} (p : PrintOrder D) :=
  pairWords (encodeList (p.ids.map (cornersWord p.name D)))
    (pairWords (encodeList (p.pins.map (pinWord p.name)))
      (encodeList (p.welds.map (weldWord p.name))))

end

theorem listOnce {X : A → Type} [∀ x, DecidableEq (X x)]
    {l : ∀ x, Listing (X x)} {c : ∀ x, X x → Word}
    (p : Given w l c) (inj : ∀ x, Function.Injective (c x)) :
    Rows w (fun i => (l i).unique) c := Rows.dedup p inj

section
variable {n m : ℕ}

def spinePins (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  (tieList (n+3*m)).unique.map (trunkPin u hu Q)

def extraPins (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  (extraList u hu Q).unique.map (Wire.tie u hu)

def framePins (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  spinePins u hu Q ++ extraPins u hu Q

theorem framePins_eq (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    (framePins u hu Q).Perm (frame u hu Q).pins := by
  apply List.Perm.append _ ((fullPerm _).map _)
  simp only [backbone,Trunk.board,List.map_map]
  exact (fullPerm _).map _

def ends {F : Type} (p : Pin F) := (p.src,p.dst)

theorem frameWelds_eq (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    ((frame u hu Q).pins.map ends) = (frame u hu Q).welds := by
  simp only [frame,backbone,Trunk.board,List.map_append,List.map_map]
  rfl

def frameOrder (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    PrintOrder (frame u hu Q) where
  name := frameName
  inj := frameInj
  ids := (frameList u hu Q).unique
  complete := fullPerm _
  pins := framePins u hu Q
  pin_eq := framePins_eq u hu Q
  welds := (framePins u hu Q).map ends
  weld_eq := (frameWelds_eq u hu Q) ▸ (framePins_eq u hu Q).map ends

end

end
end VertexDecision.Universal.Printer
