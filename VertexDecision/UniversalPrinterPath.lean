import VertexDecision.UniversalPrinterGrid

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

variable {p : ∀ x, Tap (Q x)} {s : ∀ x, Site (Q x)}

theorem pole_ok (p : Port) : poleAt (localPort (portMark p)) = poleAt p := by
  obtain ⟨s,i,l⟩ := p
  have e : (VertexMachine.Board.sample (VertexMachine.Board.tag s l)).swap = s.swap := by cases s <;> rfl
  simp only [poleAt,localPort,portMark,show (VertexMachine.Board.tag s l).2.2 = l from rfl,
    Port.direction,choice,designs_eq,e]

theorem peerT (h : Fast w fun i => tapCode (p i)) :
    Fast w fun i => tapCode (p i).peer := by
  have a := left h
  have b := right a
  have c := right b
  have d := right c
  exact ((left a).pair ((left b).pair ((left c).pair
    ((left d).pair ((leftSmall h).post (fun v => [!v])))))).pair (right h)

theorem portT (h : Fast w fun i => tapCode (p i)) (q : Small w x) :
    Point w fun i => atPort (p i).port (x i) := by
  have e := portSmall h
  have a := nodeT (ownerRead h)
  have b := Point.table (e.map fun v => VertexMachine.Board.point v 0)
  have c : Point w fun i => (p i).port.base := by
    apply (b.add a).change
    intro i
    rw [VertexMachine.Board.point_eq,delta,sub_add_cancel,pole_eq]
    cases poleAt (p i).port <;> simp [Pole.ray]
  have d := Point.table ((e.prod q).map fun v =>
    (east (poleAt (localPort v.1))).ray v.2.1 + (poleAt (localPort v.1)).ray v.2.2)
  exact (d.add c).change fun i => by simp only [pole_ok,atPort]

def siteCode {m n : ℕ} {Q : Fin m → Equation (Fin n)} : Site Q → Word :=
  sigma tapCode (fun _ => VertexMachine.key)

theorem siteInj {m n : ℕ} {Q : Fin m → Equation (Fin n)} :
    Function.Injective (siteCode (Q:=Q)) := sigma_inj tap_inj (fun _ => key_inj)

def sites {m n : ℕ} (Q : Fin m → Equation (Fin n)) : Listing (Site Q) :=
  (taps Q).sigma fun t => Listing.fin (extent t.kind)

theorem sitesT (z : EquationTime w Q) :
    Given w (fun i => sites (Q i)) (fun _ => siteCode) := by
  apply Given.sigmaRows (ts:=fun x t => Listing.fin (extent t.kind)) (tapList z)
  intro B v j i hw hi
  exact VertexMachine.Board.finite ((devSmall hi).post (fun d => rep (extent d.kind)))

theorem siteNumT (h : Fast w fun i => siteCode (s i)) :
    Small w fun i => (s i).2.val := by
  have b (i : A) : (s i).2.val < 57 := by
    apply lt_of_lt_of_le (s i).2.isLt
    cases (s i).1.kind <;> decide
  exact (Small.fin (f:=fun i => (⟨(s i).2.val,b i⟩ : Fin 57)) (right h)).map Fin.val

theorem siteInfo (h : Fast w fun i => siteCode (s i)) :
    Small w fun i => ((s i).1.kind,(s i).1.left,(s i).2.val) := by
  have a : Fast w fun i => tapCode (s i).1 := left h
  exact ((devSmall a).map Device.kind).prod ((leftSmall a).prod (siteNumT h))

theorem locT (h : Fast w fun i => siteCode (s i)) :
    Point w fun i => loc (s i) :=
  portT (p:=fun i => (s i).1) (left h) ((siteInfo h).map fun z => way z.1 z.2.1 z.2.2)

theorem fromT (h : Fast w fun i => siteCode (s i)) :
    Point w fun i => fromAt (s i) :=
  portT (p:=fun i => (s i).1) (left h) ((siteInfo h).map fun z => orig z.1 z.2.1 z.2.2)

end
end VertexDecision.Universal.Printer
