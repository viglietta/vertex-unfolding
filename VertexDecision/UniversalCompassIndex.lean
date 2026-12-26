import VertexDecision.UniversalCompassStart

noncomputable section
namespace VertexDecision.Universal.Compass
open Flare Tilt VertexDecision.Dyadic SmallRoot
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Pins Branches

variable {U K R : Type} {A : Pins U K R} {P : A.Ancestry}
    {C M : R → P2} {w : U → ℝ}

abbrev Trip (R : Type) := (R × R) × (R × R) × (R × R)
abbrev Index (R : Type) := (Bool × Fin 3) × Trip R
abbrev Trial (R : Type) := (Bool × Bool) × Index R

def line (a b c : ℚ) (i : Fin 3) : Expr :=
  if i = 0 then cut a b 0 0 1
  else cut (-b) a (a*a+b*b-c) c (if i = 1 then 1 else -1)

def atom (C : R → P2) (k : Index R) :=
  let v := C k.2.1.1 - C k.2.1.2
  let p := if k.1.1 then quarter v else v
  line p.1 p.2 (limit C k.2.2.1.1 k.2.2.1.2 k.2.2.2.1 k.2.2.2.2) k.1.2

def magnitude (n : ℕ) := 50*(n+1)
def level := (cut 0 0 0 0 0).rank
def direction (n : ℕ) (C : R → P2) (k : Trial R) : Bool × ℚ :=
  (k.1.1,probe (magnitude n) level (atom C k.2) k.1.2)

theorem height (C : R → P2) (k : Index R) : (atom C k).rank = level := by
  unfold atom line
  dsimp only
  split <;> rfl

theorem line_ready {n : ℕ} {a b c : ℚ}
    (x : SmallRat (n+n+1) a) (y : SmallRat (n+n+1) b) (s : SmallRat (cost n) c) (i : Fin 3) :
    (line a b c i).ready (magnitude n) := by
  have e : n+n+1 ≤ magnitude n := by unfold magnitude;omega
  have one : SmallRat (magnitude n) ((1:ℚ):ℝ) := by simpa using SmallRat.one (magnitude n)
  have zero : SmallRat (magnitude n) ((0:ℚ):ℝ) := by simpa using SmallRat.zero (magnitude n)
  unfold line
  split
  · exact ⟨⟨x.mono e,one,zero⟩,y.mono e,zero⟩
  have z : SmallRat (magnitude n) (((a*a+b*b-c):ℚ):ℝ) := by
    push_cast
    exact (((x.mul x).add (y.mul y)).sub s).mono (by unfold cost magnitude;omega)
  have t : SmallRat (magnitude n) ((if i = 1 then 1 else -1 : ℚ):ℝ) := by
    split
    · exact one
    simpa only [Rat.cast_neg] using one.neg
  have neg : SmallRat (magnitude n) ((-b:ℚ):ℝ) := by rw [Rat.cast_neg]; exact y.neg.mono e
  exact ⟨⟨neg,t,z⟩,x.mono e,s.mono (by unfold cost magnitude;omega)⟩

theorem measured {n : ℕ} (h : ∀ i, SmallRat2 n (real2 (C i))) (k : Index R) :
    (atom C k).ready (magnitude n) := by
  have x := (h k.2.1.1).1.sub (h k.2.1.2).1
  have y := (h k.2.1.1).2.sub (h k.2.1.2).2
  have z := limit_cost h k.2.2.1.1 k.2.2.1.2 k.2.2.2.1 k.2.2.2.2
  simp only [real2] at x y
  unfold atom
  dsimp only
  split
  · apply line_ready _ _ z
    · simpa only [quarter,Prod.snd_sub,Rat.cast_sub] using y
    simpa only [quarter,Prod.fst_sub,Rat.cast_neg,Rat.cast_sub] using x.neg
  apply line_ready _ _ z
  · simpa only [Prod.fst_sub,Rat.cast_sub] using x
  simpa only [Prod.snd_sub,Rat.cast_sub] using y

end VertexDecision.Universal.Compass
