import VertexDecision.UniversalWireEnds

namespace VertexDecision.Universal.Wire
open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (LeadsOf along grid fortieths arm reach eight)

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

def forkPin (u : ℤ) (z : Slot) (b k : Bool) :=
  if k then
    if b then Lattice.focus u z 3 + (eight u,fortieths u 35)
    else Lattice.focus u z 3 - (eight u,fortieths u 35)
  else if b then Lattice.firstTip u z + (0,reach u)
  else Lattice.second u (Lattice.firstTip u z) - (0,reach u)

theorem fork_end (p : Tap Q) (h : p.dev = .hinge) (k : Bool) :
    landing u p.port p.kind k = forkPin u p.port.slot p.left k := by
  have r : p.kind = .hinge := by rw [Tap.kind,h]; rfl
  have v := p.oriented
  rw [r] at v
  change poleAt p.port = if p.left then Pole.top else Pole.bottom at v
  obtain ⟨e,t⟩ := p.source r
  have j : p.port.num = 3 := congrArg (fun q => q.port.num) t
  rw [offset,v,r,j]
  cases k <;> cases p.left <;> ext <;>
    simp [forkPin,goal,east,Pole.ray,Lattice.firstTip,Lattice.second,reach,grid,along,eight,Lattice.whole,Lattice.factor,Bar.scale,arm,fortieths] <;> ring

def barPin (u : ℤ) (z : Slot) (i : Fin 8) (b : Bool) :=
  let s := Bar.scale (u^4)
  let p := Lattice.focus u z i - grid u (0,50)
  Bar.point s (SocketBlock.center s p (!b)) (SocketBlock.post (!b) .stem)

theorem bar_end (p : Tap Q) {t : Bool} (h : p.dev = .bar t) (k : Bool) :
    landing u p.port p.kind k = barPin u p.port.slot p.port.num p.left := by
  have r : p.kind = .bar := by rw [Tap.kind,h]; rfl
  have v := p.oriented
  rw [r] at v
  change poleAt p.port = if p.left then Pole.bottom else Pole.top at v
  rw [offset,v,r]
  cases p.left <;> ext <;>
    simp [barPin,goal,east,Pole.ray,SocketBlock.center,SocketBlock.post,Bar.joint,
      Bar.upside,Bar.point,grid,along,fortieths,Lattice.factor,Bar.scale] <;> ring

end VertexDecision.Universal.Wire
