import VertexDecision.UniversalDispatch
import VertexDecision.UniversalSocketBound
import VertexDecision.UniversalLatticeOffsets

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build VertexDecision.Universal.Lattice

def Pin.map {I F : Type} (f : I → F) (p : Pin I) : Pin F :=
  ⟨f p.src,f p.dst,p.left,p.right⟩

structure Block (I : Type) where
  data : Board I
  first : List I
  last : List I

structure Embedded {I F : Type} (B : Block I) (D : Board F) (a b : F) where
  port : I ↪ F
  keep : ∀ i, ∀ q ∈ B.data.corners i, q ∈ D.corners (port i)
  link : ∀ p ∈ B.data.pins, p.map port ∈ D.pins
  stiff : ∀ p ∈ B.data.welds, (port p.1,port p.2) ∈ D.welds ∨ (port p.2,port p.1) ∈ D.welds
  source : ∀ i ∈ B.first, D.joined (port i) a
  target : ∀ i ∈ B.last, D.joined (port i) b

variable {I F : Type} {B : Block I} {D : Board F} {a b : F} {u : ℤ} {p q : XY} {x y : V2}

theorem Embedded.mark (e : Embedded B D a b) {i : I} (m : p ∈ B.data.corners i)
    (coord : At u p x) : D.mark (unit u) (e.port i) x :=
  coord.mark (e.keep i p m)

theorem Embedded.pin (e : Embedded B D a b) {i j : I}
    (m : (⟨i,j,p,q⟩ : Pin I) ∈ B.data.pins) (left : At u p x) (right : At u q y) :
    D.pinAt (unit u) (e.port i) (e.port j) x y :=
  left.pin right (e.link _ m)

namespace SocketBlock
open Bar Piece

def packageFor {z : ℤ} {k : ℝ} (r : Mark z k) (p : XY) : Block Piece :=
  ⟨board r p,[rack false .stem],[rack true .stem]⟩

theorem fits {z : ℤ} {k : ℝ} {r : Mark z k} (h : 0 < z)
    (e : Embedded (packageFor r p) D a b) : Rod D (units z) a b k := by
  let c : Contains D r p := ⟨e.port,e.keep,e.link,e.stiff⟩
  exact c.rod h (e.source _ (.head _)) (e.target _ (.head _))

def packet (u : ℤ) (h : 0 < u) (long : Bool) (p : XY) : Block Piece :=
  packageFor (rhombus (if long then 10000000 else 0) (u^4) (by positivity)) p

theorem packet_ok {h : 0 < u} {long : Bool} (e : Embedded (packet u h long p) D a b) :
    Rod D (unit u) a b (if long then rate u^4 else 0) := by
  rw [← rise_shift]
  exact fits (scale_pos (by positivity)) e

end SocketBlock
end VertexDecision.Universal
