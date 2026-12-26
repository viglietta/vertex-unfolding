import VertexDecision.UniversalRunCoordinates

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Universal

namespace VertexMachine.UniversalRun
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word}

open VertexDecision.Tilt VertexDecision.Ten VertexDecision.Universal.Stock
open Param (constant negQ)
variable {L : A → ℚ} {m i : A → ℕ}

def receiver (L : ℚ) : List P2 :=
  [(-9/4*L,117/80),(-3/2*L,33/40),(0,0),(9/4*L,99/80),(0,2*L)]

def socketCode (L : ℚ) := outline ((List.finRange 10).map (base L))

def stepCode (L : ℚ) (m : ℕ) (j : Bool) (i : ℕ) :=
  pairWords (Binary.number i) (pairWords (Binary.number (i+1))
    (pairWords (xy (attachment L j m i)) (xy (0,0))))

def row (L : ℚ) (m : ℕ) (j : Bool) :=
  pairWords (encodeList ((List.range (m+4)).map fun i => outline (polygon L j m i)))
    (encodeList ((List.range (m+3)).map (stepCode L m j)))

def packet (L : ℚ) (m : ℕ) :=
  pairWords (socketCode L) (pairWords (outline (receiver L))
    (pairWords (row L m false) (row L m true)))

theorem receiverT (h : Qval w L) : Fast w fun x => outline (receiver (L x)) := by
  have a := (mulQ (constant (-9/4)) h).pair (constant (117/80))
  have b := (mulQ (constant (-3/2)) h).pair (constant (33/40))
  have c := (constant (w:=w) 0).pair (constant 0)
  have d := (mulQ (constant (9/4)) h).pair (constant (99/80))
  have e := (constant 0).pair (mulQ (constant 2) h)
  exact a.pair (b.pair (c.pair (d.pair (e.pair (Fast.const [])))))

theorem stepT (h : Qval w L) (b : Len w m) (k : Len w i) (j : Bool) :
    Fast w fun x => stepCode (L x) (m x) j (i x) :=
  (emitNat k).pair ((emitNat (k.add (Len.const 1))).pair
    ((pinT h b k j).pair (Fast.const (xy (0,0)))))

theorem rowT (h : Qval w L) (b : Len w m) (j : Bool) :
    Fast w fun x => row (L x) (m x) j := by
  have p := Universal.rangeT (b.add (Len.const 4))
  have q := Universal.rangeT (b.add (Len.const 3))
  exact (Rows.transform p (d:=fun x i => outline (polygon (L x) j (m x) i))
    fun t i e k => polygonT (h.via t e) (b.via t e) (i:=i) k j).pair
    (Rows.transform q (d:=fun x => stepCode (L x) (m x) j)
      fun t i e k => stepT (h.via t e) (b.via t e) (i:=i) k j)

theorem packetT (h : Qval w L) (b : Len w m) :
    Fast w fun x => packet (L x) (m x) :=
  (fixedT (List.finRange 10) (fun x => base (L x)) (baseT h)).pair
    ((receiverT h).pair ((rowT h b false).pair (rowT h b true)))

def stockInput (x : Counts × ℚ) := pairWords (x.1.code rep) (ratWord x.2)

theorem stockT :
    Fast stockInput fun x => pairWords (Binary.number x.1.size) (packet x.2 x.1.size) := by
  have h := Fast.self stockInput
  have b := countT.via Prod.fst (left h)
  exact (emitNat b).pair (packetT (L:=Prod.snd) (right h) b)

end
end VertexMachine.UniversalRun

