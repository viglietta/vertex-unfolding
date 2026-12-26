import VertexDecision.UniversalDecode
import VertexDecision.Bracing

noncomputable section
namespace VertexDecision.Universal
open Flare Trace Trace.Build Slide
open VertexDecision.Array (Equation schedule)

variable {F : Type} {D : Board F} {d s : ℝ}
    {n m : ℕ} {Q : Fin m → Equation (Fin n)} {z : Slot}

def frontLine (z : Slot) (i : Fin 8) (t : Build.Test) : V2 :=
  if i.val < 4 then tangent z + t.skew • transverse z else N

def inward (z : Slot) (i : Fin 8) : V2 :=
  if i.val < 4 then if i = 1 then -transverse z else transverse z
  else if i = 4 ∨ i = 6 then E else -E

def request (D : Board F) (d s : ℝ) (a b : F) (z : Slot) (i : Fin 8) : Device → Prop
  | .check t => Probe D d a b (focus z i) (focus z i - t.rise (s^4) • inward z i)
      (frontLine z i t) (inward z i)
  | .hinge => riseTip D d s a b (firstTip s z) ∧ key D d s a b (firstTip s z) ∧
      elbow D d s a b (firstTip s z)
  | .bar long => Rod D d a b (if long then s^4 else 0)

structure Plan (D : Board F) (d s : ℝ) (Q : Fin m → Equation (Fin n)) where
  owner : Node → F
  scale : 0 < d
  tiny : Tiny s
  serves : ∀ z, z.used (n+3*m) → ∀ i t, code Q z i = some t →
    request D d s (owner z.left) (owner z.right) z i t

namespace Plan
variable (P : Plan D d s Q)

theorem guide (use : z.used (n+3*m)) (bay : PinBay Q z) :
    Guide D d s (P.owner z.left) (P.owner z.right) (tangent z) (transverse z) := by
  have a := P.serves z use 0 _ bay.1
  have b := P.serves z use 1 _ bay.2.1
  have c := P.serves z use 2 _ bay.2.2.1
  obtain ⟨r,k,l⟩ := P.serves z use 3 _ bay.2.2.2
  simp [request,frontLine,inward,Build.Test.skew,Build.Test.rise] at a b c
  refine ⟨?_,firstTip s z,middleTest s z,800,2500,by norm_num,
    by linarith only [P.tiny.2],?_,nearby P.tiny z 1 (by decide),?_,r,k,l,?_,?_,?_⟩
  · cases e : z.swap <;> simp [tangent,transverse,e]
  · rw [(positions s z).1]
    exact nearby P.tiny z 0 (by decide)
  · rw [(positions s z).2]
    exact nearby P.tiny z 2 (by decide)
  · rwa [(positions s z).1,add_sub_cancel]
  · simpa only [middleTest,add_sub_cancel] using b
  rwa [(positions s z).2,add_sub_cancel]

theorem gauge (use : z.used (n+3*m)) (t : Build.Test) (zero : t.rise (s^4) = 0)
    (l : code Q z 0 = some (.check t)) (r : code Q z 1 = some (.check t)) :
    Gauge D d (P.owner z.left) (P.owner z.right)
      (tangent z + t.skew • transverse z) (transverse z) := by
  refine ⟨focus z 0,focus z 1,?_,?_⟩
  · simpa [request,frontLine,inward,zero] using P.serves z use 0 _ l
  simpa [request,frontLine,inward,zero] using P.serves z use 1 _ r

theorem incline (use : z.used (n+3*m)) (dir : z.swap = false)
    (l : code Q z 0 = some (.check .slant)) (r : code Q z 1 = some (.check .slant)) :
    Gauge D d (P.owner z.left) (P.owner z.right) (E+N) N := by
  simpa [tangent,transverse,dir,Build.Test.skew] using P.gauge use .slant rfl l r

theorem column (i j : ℕ) (a : i < n+3*m) (b : j < n+3*m) :
    Gauge D d (P.owner (.aux i j)) (P.owner (.main (i+1) (j+1))) N E := by
  simpa [tangent,transverse,Slot.swap,Build.Test.skew,Slot.left,Slot.right] using
    P.gauge (z:=.link i j) ⟨a,b⟩ .zero rfl rfl rfl

end Plan
end VertexDecision.Universal
