import VertexDecision.UniversalPanel

namespace VertexDecision.Universal.Lattice
open Flare Trace

inductive Member
  | top | low | first | last | upperKey | lowerKey
  deriving DecidableEq, Fintype

namespace Member

def diag (u : ℤ) : XY := (square u,-square u)

def keep (u : ℤ) (o : XY) : Member → List XY
  | top => [o,o+(half u,halfRate u),o+(-half u,halfRate u),o+(0,reach u)]
  | low => let p := second u o
           [p,p+(half u,-halfRate u),p+(-half u,-halfRate u),p-(0,reach u)]
  | first | last => [0,diag u]
  | upperKey => [o+(hub u+(-twentieth u,-twentieth u)),o+(hub u+(twentieth u,-twentieth u)),
      o+(hub u+(0,twentieth u))]
  | lowerKey => let z := second u o+(-eight u,square u)
                [z,z+(twentieth u,0),z+(0,twentieth u)]

def block (u : ℤ) (o : XY) : Block Member where
  first := [top,upperKey]
  last := [low,lowerKey]
  data := {
    corners := keep u o
    pins := [⟨top,first,o,0⟩,⟨first,last,diag u,0⟩,⟨last,low,diag u,second u o⟩]
    welds := []
  }

variable {F : Type} {D : Board F} {a b : F} {u : ℤ} {o : XY} {x : V2}

theorem tip (hu : 0 < u) (coord : At u o x)
    (e : Embedded (block u o) D a b) : riseTip D (unit u) (rate u) a b x := by
  unfold riseTip
  simp only [neg_div]
  have s : 0 < rate u := by unfold rate; positivity
  have g := second_ok hu coord
  have m := half_ok u
  have n := halfRate_ok hu
  refine ⟨e.port top,e.port low,e.port.injective.ne (by decide),
    ⟨e.source _ (.head _),e.mark (.head _) coord,e.mark (.tail _ (.head _)) (coord.add (m.xy n)),
      e.mark (.tail _ (.tail _ (.head _))) (coord.add (m.neg.xy n)),?_⟩,
    ⟨e.target _ (.head _),e.mark (.head _) g,e.mark (.tail _ (.head _)) (g.add (m.xy n.neg)),
      e.mark (.tail _ (.tail _ (.head _))) (g.add (m.neg.xy n.neg)),?_⟩⟩
  · convert (show rate u/2 ≠ 0 by positivity) using 1
    simp [Plane.det]; ring
  convert (show -(rate u/2) ≠ 0 by exact neg_ne_zero.mpr (by positivity)) using 1
  simp [Plane.det]; ring

theorem lock (hu : 0 < u) (coord : At u o x)
    (e : Embedded (block u o) D a b) : key D (unit u) (rate u) a b x := by
  unfold key
  simp only [neg_div]
  have h := hub_ok hu
  have k := twentieth_ok u
  have z := LR.zero u
  have t := (second_ok hu coord).add ((eight_ok u).neg.xy (square_ok hu))
  refine ⟨e.port upperKey,e.port lowerKey,_,_,e.port.injective.ne (by decide),
    ⟨e.source _ (.tail _ (.head _)),
      e.mark (.head _) (coord.add (h.add (k.neg.xy k.neg))),
      e.mark (.tail _ (.head _)) (coord.add (h.add (k.xy k.neg))),
      e.mark (.tail _ (.tail _ (.head _))) (coord.add (h.add (z.xy k))),?_⟩,
    ⟨e.target _ (.tail _ (.head _)),e.mark (.head _) t,e.mark (.tail _ (.head _)) (t.add (k.xy z)),
      e.mark (.tail _ (.tail _ (.head _))) (t.add (z.xy k)),?_⟩⟩
  all_goals norm_num [Plane.det,Universal.hub]

theorem bend (hu : 0 < u) (coord : At u o x)
    (e : Embedded (block u o) D a b) : elbow D (unit u) (rate u) a b x := by
  have v := (square_ok hu).xy (square_ok hu).neg
  refine ⟨e.port top,e.port low,e.port first,e.port last,_,_,_,_,
    e.source _ (.head _),e.target _ (.head _),
    e.pin (.head _) coord (At.zero u),e.pin (.tail _ (.head _)) v (At.zero u),
    e.pin (.tail _ (.tail _ (.head _))) v (second_ok hu coord),?_,?_⟩
  all_goals simp [sq2,dot2]; ring

theorem installed {z : Slot} (hu : 0 < u)
    (e : Embedded (block u (firstTip u z)) D a b) :
    request D (unit u) (rate u) a b z 3 .hinge :=
  ⟨tip hu (firstTip_ok hu z) e,lock hu (firstTip_ok hu z) e,bend hu (firstTip_ok hu z) e⟩

end Member
end VertexDecision.Universal.Lattice
