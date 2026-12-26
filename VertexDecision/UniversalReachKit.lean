import VertexDecision.UniversalReach
import VertexDecision.UniversalParts

noncomputable section
namespace VertexDecision.Universal
open Flare Relation Trace Trace.Build
open VertexDecision.Array (Equation)

variable {F : Type} {D : Board F} {a b c : F} {d s : ℝ}
    {n m : ℕ} {Q : Fin m → Equation (Fin n)}

theorem Plan.reach (P : Plan D d s Q) {v : Node} (used : v.used (n+3*m)) :
    ReflTransGen D.adj (P.owner (.main 0 0)) (P.owner v) := by
  cases v with
  | main i j => exact P.circuit.reachA (i:=i) (j:=j) used.1 used.2
  | aux i j => exact P.circuit.reachB (i:=i) (j:=j) used.1 used.2

theorem Plan.conn (P : Plan D d s Q)
    (attached : ∀ i, ∃ v : Node, v.used (n+3*m) ∧ ReflTransGen D.adj (P.owner v) i) :
    ∀ i, ReflTransGen D.adj (P.owner (.main 0 0)) i := by
  intro i
  obtain ⟨v,u,h⟩ := attached i
  exact (P.reach u).trans h

theorem SocketBlock.package_path {k : ℝ} {z : ℤ} {r : Bar.Mark z k} {p : XY}
    (e : Embedded (packageFor r p) D a b)
    (l : ReflTransGen D.adj c a) (h : ReflTransGen D.adj c b) (j : Piece) :
    ReflTransGen D.adj c (e.port j) := by
  let g : Contains D r p := ⟨e.port,e.keep,e.link,e.stiff⟩
  apply g.attach _ j
  intro up
  cases up
  · exact l.trans (Board.adj.reverse (e.source _ (.head _)).path)
  exact h.trans (Board.adj.reverse (e.target _ (.head _)).path)

namespace Lattice

variable {u : ℤ} {hu : 0 < u} {z : Slot} {i : Fin 8} {t : Device}
    {r : Node → F}

theorem station_path (e : Embedded (station u hu z i t) D a b)
    (l : ReflTransGen D.adj c a) (h : ReflTransGen D.adj c b) (j : Pieces t) :
    ReflTransGen D.adj c (e.port j) := by
  cases t with
  | check =>
    change Bool at j
    cases j
    · exact l.trans (Board.adj.reverse (e.source _ (.head _)).path)
    exact h.trans (Board.adj.reverse (e.target _ (.head _)).path)
  | hinge =>
    change Member at j
    change Embedded (Member.block u (firstTip u z)) D a b at e
    have top := l.trans (Board.adj.reverse (e.source _ (.head _)).path)
    have first : ReflTransGen D.adj c (e.port .first) :=
      top.tail ⟨_,e.link _ (.head _),.inl ⟨rfl,rfl⟩⟩
    cases j with
    | top => exact top
    | low => exact h.trans (Board.adj.reverse (e.target _ (.head _)).path)
    | first => exact first
    | last => exact first.tail ⟨_,e.link _ (.tail _ (.head _)),.inl ⟨rfl,rfl⟩⟩
    | upperKey => exact l.trans (Board.adj.reverse (e.source _ (.tail _ (.head _))).path)
    | lowerKey => exact h.trans (Board.adj.reverse (e.target _ (.tail _ (.head _))).path)
  | bar => exact SocketBlock.package_path e l h j

theorem at_job (P : Plan D d s Q) {p : Address Q}
    (e : Embedded (blockAt u hu p) D (P.owner p.val.port.slot.left) (P.owner p.val.port.slot.right))
    (j : StationPart p) : ReflTransGen D.adj (P.owner (.main 0 0)) (e.port j) := by
  obtain ⟨v,w⟩ := Trace.endpoints (s:=p.val.port.slot) (L:=n+3*m) p.val.use
  exact station_path e (P.reach v) (P.reach w) j

theorem assembled (small : 10^9 ≤ u)
    (e : ∀ p : Address Q, Embedded (blockAt u hu p) D
      (r p.val.port.slot.left) (r p.val.port.slot.right))
    (cover : ∀ i, (∃ v : Node, v.used (n+3*m) ∧ D.joined i (r v)) ∨
      ∃ q : Parts Q, i = (e q.1).port q.2) :
    ∀ i, ReflTransGen D.adj (r (.main 0 0)) i := by
  let P : Plan D (unit u) (rate u) Q := Supplied.plan (hu:=hu) (r:=r) small (fun p => ⟨e p⟩)
  intro i
  obtain ⟨v,h,j⟩|⟨q,rfl⟩ := cover i
  · exact (P.reach h).trans (Board.adj.reverse j.path)
  exact at_job P (p:=q.1) (e q.1) q.2

end Lattice
end VertexDecision.Universal
