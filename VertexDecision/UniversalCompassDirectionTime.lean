import VertexDecision.UniversalCompassRadicalTime
import VertexDecision.UniversalCompassSelect

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.Compass
open Cap Cap.Pins Tilt VertexDecision.Dyadic
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}
  {M C : ∀ i, R i → Tilt.P2}


open VertexMachine.Board (prod)

def byte (b : Bool) : Word := [b]
def code (c : Bool × ℚ) := pairWords [c.1] (ratWord c.2)

def sampleName {R : Type} (e : R → Word) :=
  let p := prod e e
  prod (prod byte byte) (prod (prod byte (@VertexMachine.key 3)) (prod p (prod p p)))

theorem enumerateT {X : A → Type} {f : ∀ i, X i → Word} {l : ∀ i, List (X i)}
    (rows : Rows w l f) : Rows w (fun i => candidates (l i)) (fun i => sampleName (f i)) := by
  have d : Rows w (fun _ => [false,true]) (fun _ => byte) := Fast.const _
  have p := VertexMachine.Universal.productT rows rows
  exact VertexMachine.Universal.productT (VertexMachine.Universal.productT d d)
    (VertexMachine.Universal.productT (VertexMachine.Universal.productT d (VertexMachine.enum (Len.const 3)))
      (VertexMachine.Universal.productT p (VertexMachine.Universal.productT p p)))

theorem diffT {p q : A → P2} (h : Fast w fun i => xy (p i)) (g : Fast w fun i => xy (q i)) :
    Fast w fun i => xy (p i - q i) :=
  (subQ (left h) (left g)).pair (subQ (right h) (right g))

theorem quarterT {p : A → P2} {b : A → Bool} (h : Fast w fun i => xy (p i))
    (g : Bit w b) : Fast w fun i => xy (if b i then quarter (p i) else p i) :=
  (g.branch ((right h).pair (negQ (left h))) h).change fun i => by cases e : b i <;> rfl

theorem ratioTime {p q : A → P2} (h : Fast w fun i => xy (p i)) (g : Fast w fun i => xy (q i)) :
    Qval w fun i => ratio (p i) (q i) :=
  divQ (powQ (subQ (mulQ (left h) (right g)) (mulQ (right h) (left g))) 2)
    (addQ (mulQ (left h) (left h)) (mulQ (right h) (right h)))

omit [∀ i, DecidableEq (R i)] [∀ i, Fintype (R i)] in
theorem directionT (c : Maps w e (fun _ => xy) C) (t : Len w n)
    {j : ∀ i, Trial (R i)} (b : Fast w fun i => sampleName (e i) (j i)) :
    Fast w fun i => code (direction (n i) (C i) (j i)) := by
  have ub := left (right b)
  have trip := right (right b)
  have sub {x : ∀ i, R i × R i} (k : Fast w fun i => prod (e i) (e i) (x i)) :
      Fast w fun i => xy (C i (x i).1 - C i (x i).2) :=
    diffT (c.get (x:=fun i => (x i).1) (left k)) (c.get (x:=fun i => (x i).2) (right k))
  have p := quarterT (sub (x:=fun i => (j i).2.2.1) (left trip))
    (b:=fun i => (j i).2.1.1) (left ub)
  have a := sub (x:=fun i => (j i).2.2.2.1) (left (right trip))
  have d := sub (x:=fun i => (j i).2.2.2.2) (right (right trip))
  exact (left (left b)).pair (parameterT t (left p) (right p) (ratioTime a d)
    (j:=fun i => (j i).2.1.2) (right ub) (z:=fun i => (j i).1.2) (right (left b)))

end VertexDecision.Universal.Compass
