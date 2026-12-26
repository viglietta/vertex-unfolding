import VertexDecision.UniversalWideTimeRoster

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Outline Cap.Pins Flare DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000
variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]
    {A : Pins U K R} {sel : Nonroot A.strip.root → Fin 3}


attribute [local instance] Scan.diskDE Scan.edgeDE
attribute [local instance 2000] Scan.ordWalls Scan.ordDisks
open Cap.Patch

variable [DecidableEq R] [DecidableEq U] [DecidableEq K]
    (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    {task : Prop} {n b : ℕ} {C M : R → Tilt.P2} {F : U → Tilt.P2} {w : U → ℝ}

theorem prepareRoster (data : A.RawData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    ∃ h : Roster A (Redrawn.Scan.printed A r k C M F n b) task,
      h.order = (Redrawn.Scan.roof A r k C M F n b (Redrawn.Scan.marks A r k)).order := by
  let l := inputBits n (fixedBits n b) b
  let s := Redrawn.Scan.marks A r k
  let out := Redrawn.Scan.roof A r k C M F n b s
  let head := (Scan.compile A r k C M F n b).head
  let point := GridSweep.xyz ∘ out.pos
  let G := Redrawn.Scan.routes A r k
  let pool := roofSet A (Scan.order k) (order_all k) r
  let key := Redrawn.Scan.outline A (Scan.order k) (order_all k) r
  let D := UnitDisk A.WallIndex s
  have count : Nat.card D + 1 ≤ l := by
    have size := (A.final_counts s).2
    unfold l inputBits D
    omega
  obtain ⟨which,L,rank,p,price,yes,large,sorted⟩ := Redrawn.Scan.layout_ok r k data capacity
  let ls := unitList pool s
  let z := Scan.ranked A (Scan.order k) (order_all k) r s out.pos head.M
  obtain ⟨space,bits,field⟩ := Angle.listed_correct ls.unique ls.all_unique head.M
    (fun d i => out.pos (.inl (.inr (i,d)))) p.space sorted (fun _ _ => rfl)
  have q : A.strip.Parameters A.sideLabel s out.order A.stripBase A.tile_count
      point Parameters.tipIndex which G head.M (slots D) head.t (4*L) rationals (fun i => (z i:ℝ)) :=
    ⟨p.core,space,p.clear,p.far,p.supports,p.ends,p.spans,p.hits,p.scale,p.many,field,
      p.height,p.positions⟩
  have cost : Prices l point head.M (slots D) head.t (fun i => (z i:ℝ)) :=
    ⟨price.positions,price.scale,price.many,price.height,fun i => (bits i).mono count⟩
  have rows := Redrawn.Scan.records_listed A (Scan.order k) (order_all k) r s out.order G
    out.pos head.M head.t l z
  have full := network_complete pool key s out.order G
  let d := Redrawn.Scan.printed A r k C M F n b
  have typ : (d.q:ℝ) = slots D := slots_at full
  refine ⟨⟨G,(Redrawn.Scan.routes_ok A r k).1,out.order,L,which,?_,?_,yes,large,rows,full,?_,rfl,rfl⟩,rfl⟩
  · rw [← typ] at q
    exact q
  · rw [← typ] at cost
    exact cost
  exact network_graph pool s out.order (Redrawn.Scan.fits A (Scan.order k) (order_all k) r) G

end

end VertexDecision.Universal.WideTime
