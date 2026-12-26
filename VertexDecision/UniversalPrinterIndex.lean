import VertexDecision.UniversalPrinterCombined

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

namespace PrintOrder
variable {F : Type} [Fintype F] {D : Board F} (p : PrintOrder D)

theorem all (i : F) : i ∈ p.ids := p.complete.mem_iff.mpr (by simp [faces])

theorem unique : p.ids.Nodup := p.complete.symm.nodup (Finset.nodup_toList _)

variable [DecidableEq F]

def rank : F ≃ Fin p.ids.length where
  toFun i := ⟨p.ids.idxOf i,List.idxOf_lt_length_of_mem (p.all i)⟩
  invFun := p.ids.get
  left_inv i := List.idxOf_get (l:=p.ids) (a:=i) (List.idxOf_lt_length_of_mem (p.all i))
  right_inv i := Fin.ext (List.Nodup.idxOf_getElem p.unique (i:=i.val) i.isLt)

def data : UniversalRun.Data where
  n := p.ids.length
  D := {
    corners := fun i => D.corners (p.rank.symm i)
    pins := p.pins.map (Pin.map p.rank)
    welds := p.welds.map (Prod.map p.rank p.rank)
  }

theorem corners_eq :
    (List.finRange p.data.n).map p.data.face = p.ids.map (fun i => points (D.corners i)) := by
  have e : (List.finRange p.ids.length).map p.ids.get = p.ids := by
    apply List.ext_getElem
    · simp
    intro i _ _
    rw [List.getElem_map,List.getElem_finRange]
    rfl
  have h := congrArg (List.map fun i => points (D.corners i)) e
  rw [List.map_map] at h
  exact h

theorem size : p.data.n = Fintype.card F := by
  change p.ids.length = _
  simpa only [faces,Finset.length_toList,Finset.card_univ] using p.complete.length_eq

end PrintOrder

variable {F : A → Type} [∀ i, Fintype (F i)]
  {D : ∀ i, Board (F i)} {p : ∀ i, PrintOrder (D i)}

theorem idsT (h : Fast w fun i => (p i).output) :
    Rows w (fun i => (p i).ids) (fun i => (p i).name) :=
  Rows.transform (cornersRows h) (fun _ _ _ a => left a)

variable [∀ i, DecidableEq (F i)]

theorem rankT (h : Fast w fun i => (p i).output)
    {f : ∀ i, F i} (q : Fast w fun i => (p i).name (f i)) :
    Fast w fun i => Binary.number ((p i).rank (f i)).val :=
  emitNat (Source.index (idsT h) (fun i => (p i).inj) f q)

theorem dataCornersT (h : Fast w fun i => (p i).output) :
    Rows w (fun i => List.finRange (p i).data.n) (fun i => (p i).data.face) := by
  have a := Rows.transform (cornersRows h) (d:=fun i x => points ((D i).corners x))
    (fun _ _ _ q => right q)
  exact a.change fun i => congrArg encodeList (p i).corners_eq.symm

theorem dataPinsT (h : Fast w fun i => (p i).output) :
    Rows w (fun i => (p i).data.D.pins) (fun _ => pinCode) := by
  apply Rows.map (f:=fun i => Pin.map (p i).rank) (pinRows h)
  intro B a j t e q
  have k := h.via j e
  exact (rankT k (f:=fun i => (t i).src) (left (left q))).pair
    ((rankT k (f:=fun i => (t i).dst) (right (left q))).pair (right q))

theorem dataWeldsT (h : Fast w fun i => (p i).output) :
    Rows w (fun i => (p i).data.D.welds) (fun _ => weldCode) := by
  apply Rows.map (f:=fun i => Prod.map (p i).rank (p i).rank) (weldRows h)
  intro B a j t e q
  have k := h.via j e
  exact (rankT k (f:=fun i => (t i).1) (left q)).pair
    (rankT k (f:=fun i => (t i).2) (right q))

theorem dataT (h : Fast w fun i => (p i).output) :
    Fast w fun i => (p i).data.code :=
  (dataCornersT h).pair ((dataPinsT h).pair (dataWeldsT h))

end
end VertexDecision.Universal.Printer
