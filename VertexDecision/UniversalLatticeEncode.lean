import VertexDecision.UniversalLatticeMachine
import VertexDecision.UniversalKit

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun

namespace VertexDecision.Universal.Lattice.Time
open Trace Trace.Build
open VertexMachine.Board (Small)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u a b : A → ℤ}
  {i j : A → ℕ} {x y : A → XY}

open scoped Classical
variable {I : Type} [Fintype I]

def label (i : I) := Binary.number ((Fintype.equivFin I) i).val
def edge (e : I × I) := pairWords (label e.1) (label e.2)
def pin (p : Pin I) := pairWords (edge (p.src,p.dst)) (pairWords (pointCode p.left) (pointCode p.right))
def pinRows (l : List (Pin I)) := encodeList (l.map pin)
def encode (b : Block I) :=
  pairWords (encodeList ((faces I).map fun i => pairWords (label i) (points (b.data.corners i))))
    (pairWords (pinRows b.data.pins)
      (pairWords (encodeList (b.data.welds.map edge))
        (pairWords (encodeList (b.first.map label)) (encodeList (b.last.map label)))))

theorem listing {Y : Type} (l : List Y) {f : A → Y → Word}
    (h : ∀ i, Fast w fun x => f x i) : Fast w fun x => encodeList (l.map (f x)) := by
  induction l with
  | nil => exact Fast.const []
  | cons a l ih => exact (h a).pair ih

theorem pinT (i j : I) (p : Point w x) (q : Point w y) :
    Fast w fun a => pin ⟨i,j,x a,y a⟩ :=
  (Fast.const (edge (i,j))).pair (p.emit.pair q.emit)

theorem encodeT {b : A → Block I}
    (c : ∀ i, Fast w fun x => points ((b x).data.corners i))
    (p : Fast w fun x => pinRows (b x).data.pins)
    (s : Fast w fun x => pairWords (encodeList ((b x).data.welds.map edge))
        (pairWords (encodeList ((b x).first.map label)) (encodeList ((b x).last.map label)))) :
    Fast w fun x => encode (b x) :=
  (listing (faces I) (f:=fun x i => pairWords (label i) (points ((b x).data.corners i)))
    (fun i => (Fast.const _).pair (c i))).pair (p.pair s)

theorem neg (h : Zval w a) : Zval w fun i => -(a i) :=
  (Param.negQ h).change fun _ => by simp

theorem xyT (h : Zval w a) (k : Zval w b) : Point w fun i => (a i,b i) := ⟨h,k⟩

theorem three {c : A → XY} (p : Point w x) (q : Point w y) (r : Point w c) :
    Fast w fun a => points [x a,y a,c a] :=
  p.emit.pair (q.emit.pair (r.emit.pair (Fast.const [])))

theorem secondT (h : Zval w u) (o : Point w x) :
    Point w fun i => second (u i) (x i) :=
  o.sub (xyT (fixed 0) (times (fixed 2) (squareT h)))

theorem diagT (h : Zval w u) : Point w fun i => Member.diag (u i) :=
  xyT (squareT h) (neg (squareT h))

theorem memberT (h : Zval w u) (o : Point w x) (m : Member) :
    Fast w fun i => points (Member.keep (u i) (x i) m) := by
  have l := fortiethsT h 20
  have r := halfRateT h
  have t := fortiethsT h 2
  have p := secondT h o
  have z := fixed (w:=w) 0
  have v := xyT z (minus (fortiethsT h 115) (squareT h))
  have d := times (factorT h) (fixed 8)
  cases m
  · exact four o (o.add (xyT l r)) (o.add (xyT (neg l) r)) (o.add v)
  · exact four p (p.add (xyT l (neg r))) (p.add (xyT (neg l) (neg r))) (p.sub v)
  · exact (Fast.const (pointCode 0)).pair ((diagT h).emit.pair (Fast.const []))
  · exact (Fast.const (pointCode 0)).pair ((diagT h).emit.pair (Fast.const []))
  · have b := xyT d (neg (squareT h))
    exact three (o.add (b.add (xyT (neg t) (neg t)))) (o.add (b.add (xyT t (neg t))))
      (o.add (b.add (xyT z t)))
  have a := p.add (xyT (neg d) (squareT h))
  exact three a (a.add (xyT t z)) (a.add (xyT z t))

theorem memberBlockT (h : Zval w u) (o : Point w x) :
    Fast w fun i => encode (Member.block (u i) (x i)) := by
  apply encodeT (b:=fun i => Member.block (u i) (x i)) (memberT h o)
  · have z := Point.const (w:=w) 0
    exact (pinT Member.top .first o z).pair ((pinT Member.first .last (diagT h) z).pair
      ((pinT Member.last .low (diagT h) (secondT h o)).pair (Fast.const [])))
  exact Fast.const (pairWords [] (pairWords
    (encodeList ([Member.top,.upperKey].map label))
    (encodeList ([Member.low,.lowerKey].map label))))

end
end VertexDecision.Universal.Lattice.Time
