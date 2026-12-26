import VertexDecision.UniversalDistanceFormula

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open VertexDecision.Universal.Wire (Sheet route)
variable {h : 0 < u} {M : Sheet u h Q → Motion} {D : Design Q s}

open VertexDecision.Universal.Wire (Frame)

abbrev Block (_Q : Fin m → Equation (Fin n)) :=
  GridPieces (n+3*m) ⊕ Wire.Site _Q
abbrev Rail (u : ℤ) (h : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  LatticeEdges (n+3*m) ⊕ Outlet.Joint u h Q

def Block.cell : Block Q → Pt := Sum.elim Trunk.place Wire.loc

def Block.face (u : ℤ) (h : 0 < u) : Block Q → Frame u h Q
  | .inl g => .inl (.inl g)
  | .inr t => Wire.tile u h t

def Block.dirs (u : ℤ) (h : 0 < u) : Block Q → Pt → Prop
  | .inl g => Trunk.sides (Trunk.mouths Q) g
  | .inr t => Wire.uses u h t

def Rail.face : Rail u h Q → Frame u h Q
  | .inl e => .inl (.inr e)
  | .inr (.inl t) => Wire.link u h t
  | .inr (.inr l) => Wire.tail l

def Rail.start : Rail u h Q → Pt
  | .inl e => Trunk.place (trunk e)
  | .inr t => Outlet.start t

def Rail.stop : Rail u h Q → Pt
  | .inl e => Trunk.place (crown e)
  | .inr t => Outlet.stop t

theorem Rail.adj (e : Rail u h Q) : step (Rail.start e) (Rail.stop e) := by
  cases e with
  | inl k => exact Trunk.walk_one k
  | inr t => exact Outlet.leg t

theorem Block.stock (u : ℤ) (h : 0 < u) (v : Block Q) :
    Wire.points u h Q (.inl (Block.face u h v)) =
      Trunk.tile u (Block.cell v) (Block.dirs u h v) := by
  cases v <;> rfl

theorem Rail.stock (e : Rail u h Q) :
    Wire.points u h Q (.inl (Rail.face e)) = Trunk.link u (Rail.start e) (Rail.stop e) := by
  rcases e with k|t|l <;> rfl

theorem Block.injective : Function.Injective (Block.cell (Q:=Q)) := by
  rintro (g|s) (k|t) e
  · exact congrArg _ (Trunk.place_inj e)
  · exact (Outlet.off_grid (.inl t : Outlet.Joint 1 (by decide) Q) g e.symm).elim
  · exact (Outlet.off_grid (.inl s : Outlet.Joint 1 (by decide) Q) k e).elim
  exact congrArg _ (Outlet.loc_inj e)

theorem frame_cases (i : Frame u h Q) :
    (∃ v : Block Q, i = Block.face u h v) ∨ ∃ e : Rail u h Q, i = Rail.face e := by
  rcases i with (g|k)|⟨s,_|_⟩|l
  · exact .inl ⟨.inl g,rfl⟩
  · exact .inr ⟨.inl k,rfl⟩
  · exact .inr ⟨.inr (.inl s),rfl⟩
  · exact .inl ⟨.inr s,rfl⟩
  exact .inr ⟨.inr (.inr l),rfl⟩

def Rail.tip (e : Rail u h Q) (b : Bool) :=
  if b then Trunk.post u (Rail.stop e) (Rail.start e)
    else Trunk.post u (Rail.start e) (Rail.stop e)

theorem Rail.injective {e f : Rail u h Q} {c d : Bool} (eq : Rail.tip e c = Rail.tip f d) :
    e = f := by
  have grid (k : LatticeEdges (n+3*m)) (b : Bool) :
      Rail.tip (.inl k : Rail u h Q) b = (Trunk.tie u (k,b)).left := by cases b <;> rfl
  have line (t : Outlet.Joint u h Q) (b : Bool) :
      Rail.tip (.inr t : Rail u h Q) b = Outlet.pos (t,b) := by cases b <;> rfl
  rcases e with k|s <;> rcases f with l|t <;> simp only [grid,line] at eq
  · exact congrArg _ (congrArg Prod.fst (Trunk.pin_inj h (a₁:=(k,c)) (a₂:=(l,d)) eq))
  · exact (Outlet.avoids _ _ eq.symm).elim
  · exact (Outlet.avoids _ _ eq).elim
  exact congrArg _ (congrArg Prod.fst (Outlet.pos_inj eq))

end VertexDecision.Universal.Distance
