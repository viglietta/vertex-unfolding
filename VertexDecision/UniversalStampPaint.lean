import VertexDecision.UniversalStampRim
import VertexDecision.UniversalDecorTimeComplete

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Stamp
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Decor (Weld Sound)
open Decor.Time (Job BaseData Request)
variable {A B : Type} {w : A → Word} {v : B → Word}
    {q : A → Job} {L : A → ℚ} {r : ∀ x, BaseData (q x)}
    {i : ∀ x, Fin (q x).a.n} {p : ∀ x, Decor.Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
    {flag sense : ∀ x, Fin (q x).a.n → Bool}
    {a : ∀ x, Sound (q x).a.D}

section
variable {q : Job}

def oldFace (q : Job) (p : Decor.Key q.a.D) (b : Bool) : Fin q.a.n :=
  (Exclusive.incidence q.a.D.pins (p,b)).1

def oldPoint (q : Job) (p : Decor.Key q.a.D) (b : Bool) : XY :=
  (Exclusive.incidence q.a.D.pins (p,b)).2

def paint (q : Job) (a : Sound q.a.D) (flag sense : Fin q.a.n → Bool)
    (L : ℚ) (r : BaseData q) : BaseData q where
  rim i := if flag i then Stamp.outline (q.a.D.corners i) (sense i) L else r.rim i
  main p b :=
    let i := oldFace q p b
    if flag i then Stamp.socket (q.a.D.corners i) (sense i) L (oldPoint q p b) none
    else r.main p b
  side z j :=
    let i := Decor.main q.flip z false
    Stamp.socket (q.a.D.corners i) (sense i) L (Decor.anchor a z) (some j)

def blank (q : Job) : BaseData q where
  rim _ := []
  main _ _ := (0,0)
  side _ _ := (0,0)

def items {n : ℕ} (f : Fin n → Bool) :=
  encodeList ((List.finRange n).map fun i => [f i])

def supply (q : Job) (a : Sound q.a.D) (flag sense : Fin q.a.n → Bool) (L : ℚ) :=
  paint q a flag sense L (blank q)

end

abbrev Bits (w : A → Word) {n : A → ℕ} (b : ∀ x, Fin (n x) → Bool) :=
  Fast w fun x => items (b x)

theorem readT (h : Fast w fun x => (q x).input) (t : Ix w i) :
    Corners w fun x => (q x).a.D.corners (i x) :=
  Decor.Time.pickT (Rows.via Data.cornersT (fun x => (q x).a) (Decor.Time.dataT h)) t

theorem bitT {n : A → ℕ} {j : ∀ x, Fin (n x)} {b : ∀ x, Fin (n x) → Bool}
    (h : Bits w b) (t : Ix w j) : Bit w fun x => b x (j x) :=
  Decor.Time.pickT (c:=fun x k => [b x k]) h t

theorem blankT (h : Fast w fun x => (q x).input) : Fast w fun x => (blank (q x)).input :=
  Decor.Time.baseT h (s:=fun x => blank (q x))
    (fun _ _ _ _ => Fast.const []) (fun _ _ _ _ _ => Fast.const (xy (0,0)))
    (fun _ _ _ _ _ => Fast.const (xy (0,0)))

theorem constT {n : A → ℕ} (h : Len w n) (b : Bool) :
    Bits w (n:=n) (fun _ _ => b) :=
  Rows.transform (VertexMachine.enum h) (d:=fun _ _ => [b]) (fun _ _ _ _ => Fast.const _)

end VertexDecision.Universal.Stamp
