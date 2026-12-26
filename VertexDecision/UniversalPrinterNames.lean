import VertexDecision.UniversalPrinterLead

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
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

def spineName {L : ℕ} : Trunk.Piece L → Word := sum gridCode latticeCode

def extraName : Extra u hu Q → Word :=
  sum (prod siteCode (fun b => [b])) leadName

def frameName : Frame u hu Q → Word := sum spineName extraName

theorem spineInj {L : ℕ} : Function.Injective (@spineName L) :=
  sum_inj grid_inj lattice_inj

theorem extraInj : Function.Injective (extraName (Q:=Q) (hu:=hu)) :=
  sum_inj (prod_inj siteInj bool_inj) leadInj

theorem frameInj : Function.Injective (frameName (Q:=Q) (hu:=hu)) :=
  sum_inj spineInj extraInj

def grids (L : ℕ) : Listing (GridPieces L) :=
  (Build.bodies L).sigma fun v => squares L (node v)

def rods (L : ℕ) : Listing (LatticeEdges L) :=
  (Build.bodies L).sigma fun v => (squares L (node v)).filter (· ≠ Trace.base _ _ _)

def spineList (L : ℕ) : Listing (Trunk.Piece L) := (grids L).sum (rods L)

def extraList (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) : Listing (Extra u hu Q) :=
  ((sites Q).prod Listing.bool).sum (leadList u hu Q)

def frameList (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) : Listing (Frame u hu Q) :=
  (spineList (n+3*m)).sum (extraList u hu Q)

end

theorem booleans : Given w (fun _ => Listing.bool) (fun _ b => [b]) := Fast.const _

theorem spineListT (h : Len w n) : Given w (fun i => spineList (n i)) (fun _ => spineName) :=
  Given.alt (gridList h) (latticeList h)

theorem extraListT (h : EquationTime w Q) (hu : ∀ i, 0 < u i) :
    Given w (fun i => extraList (u i) (hu i) (Q i)) (fun _ => extraName) :=
  Given.alt (Given.pair (sitesT h) booleans) (leadsT h hu)

theorem frameListT (h : EquationTime w Q) (hu : ∀ i, 0 < u i) :
    Given w (fun i => frameList (u i) (hu i) (Q i)) (fun _ => frameName) :=
  Given.alt (spineListT (dim h)) (extraListT h hu)

variable {s : ∀ i, Site (Q i)}

theorem supportT (hu : ∀ i, 0 < u i) (p : Fast w fun i => siteCode (s i)) :
    Fast w fun i => frameName (support (u i) (hu i) (s i)) := by
  have q : Fast w fun i => tapCode (s i).1 := left p
  have a := (Fast.const [false,false]).cat (hostRead q)
  have b := q.pair ((siteInfo p).post fun v => rep (prior v.1 v.2.1 v.2.2))
  have c := (Fast.const [true,false]).cat (b.pair (Fast.const [true]))
  have b0 : Bit w (fun i => decide ((s i).2.val = 0)) := (siteNumT p).post (fun i => [decide (i=0)])
  apply (b0.branch a c).change
  intro i
  simp only [support,decide_eq_true_eq]
  split <;> rfl

theorem tileNameT (hu : ∀ i, 0 < u i) (p : Fast w fun i => siteCode (s i)) :
    Fast w fun i => frameName (Wire.tile (u i) (hu i) (s i)) :=
  (Fast.const [true,false]).cat (p.pair (Fast.const [true]))

theorem linkNameT (hu : ∀ i, 0 < u i) (p : Fast w fun i => siteCode (s i)) :
    Fast w fun i => frameName (Wire.link (u i) (hu i) (s i)) :=
  (Fast.const [true,false]).cat (p.pair (Fast.const [false]))

theorem tailNameT {l : ∀ i, LeadsOf (u i) (hu i) (Q i)} (p : Fast w fun i => leadName (l i)) :
    Fast w fun i => frameName (Wire.tail (l i)) := (Fast.const [true,true]).cat p

end
end VertexDecision.Universal.Printer
