import VertexDecision.ReadHinge

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ} {z : Slot}

theorem axes_at (z : Slot) :
    let u := tangentFrame (tangent z) (transverse z)
    let v := transverse z
    U z 0 = u ∧ V z 0 = v ∧ U z 1 = -u ∧ V z 1 = -v ∧ U z 2 = u ∧ V z 2 = v := by
  cases h : z.swap <;>
    simp [U,V,firstPort,Port.tangent,Port.outward,Port.direction,h,choice,designs,Pole.swap,
      Pole.unit,tangentFrame,tangent,transverse,Slide.E,Slide.N,E,N,perp]

def PinBay (Q : Fin m → Equation (Fin n)) (z : Slot) :=
  code Q z 0 = some (.check .zero) ∧ code Q z 1 = some (.check .zero) ∧
    code Q z 2 = some (.check .zero) ∧ code Q z 3 = some .hinge

theorem pin_rows (Q : Fin m → Equation (Fin n)) (i j : ℕ) : PinBay Q (.across i j) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem pin_cols (Q : Fin m → Equation (Fin n)) (i j : ℕ) : PinBay Q (.rise i j) :=
  ⟨rfl,rfl,rfl,rfl⟩

namespace Scene

variable (A : Scene Q s k)

theorem read_mount (tiny : Tiny s) (use : z.used (n+3*m)) (bay : PinBay Q z)
    (left : Parallel (A.motion z.left).go) :
    Mount s z (A.motion z.left).go (A.motion z.right).go := by
  let c := (A.motion z.left).go (firstTip s z)
  let d := A.motion z.right
  let p := A.gap z c
  refine ⟨p,d.u,d.v,_,_,_,A.hinge_read use bay.2.2.2 left,?_,?_⟩
  · have a := A.compare_first use bay.1 left
    have b := A.compare_first use bay.2.1 left
    have g := A.compare_first use bay.2.2.1 left
    obtain ⟨u,v,w,x,y,t⟩ := axes_at z
    simp only [u,v,w,x,y,t,Motion.neg_vec] at a b g
    refine ⟨by norm_num,by linarith [tiny.2],?_,nearby tiny z 1 (by decide),?_,?_,b,?_⟩
    · rw [(positions s z).1]
      exact nearby tiny z 0 (by decide)
    · rw [(positions s z).2]
      exact nearby tiny z 2 (by decide)
    · rw [(positions s z).1]
      exact a
    · rw [(positions s z).2]
      exact g
  · intro x
    unfold p d
    rw [← A.relative z c x,left]
    unfold c
    rw [left]
    abel

theorem read_rows (tiny : Tiny s) (j : ℕ) (hj : j ≤ n+3*m)
    (h0 : Parallel (A.F 0 j)) (i : ℕ) (hi : i ≤ n+3*m) : Parallel (A.F i j) := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    have l := ih (by omega)
    have m := A.read_mount tiny (z := .across i j) ⟨hi,hj⟩ (pin_rows ..) l
    exact (horizontal l (m.read tiny.1 tiny.sm)).1

theorem read_all (tiny : Tiny s) (i j : ℕ) (a : i ≤ n+3*m) (b : j ≤ n+3*m) :
    Parallel (A.F i j) := by
  apply A.read_rows tiny j b _ i a
  induction j with
  | zero => exact A.initial
  | succ j ih =>
    have l := ih (by omega)
    have m := A.read_mount tiny (z := .rise 0 j) ⟨Nat.zero_le _,b⟩ (pin_cols ..) l
    exact (vertical l (m.read tiny.1 tiny.sm)).1

theorem braced (tiny : Tiny s) : Braced s (n+3*m) A.F A.W := by
  refine ⟨A.initial,?_,?_,?_⟩
  · intro i a j b
    exact A.read_mount tiny (z := .across i j) ⟨a,b⟩ (pin_rows ..) (A.read_all tiny i j a.le b)
  · intro j b
    exact A.read_mount tiny (z := .rise 0 j) ⟨Nat.zero_le _,b⟩ (pin_cols ..)
      (A.read_all tiny 0 j (Nat.zero_le _) b.le)
  · intro i a j b
    exact A.read_mount tiny (z := .rise (i+1) j) ⟨a,b⟩ (pin_cols ..)
      (A.read_all tiny _ _ a b.le)

theorem parallel (tiny : Tiny s) {v : Node} (h : v.used (n+3*m)) :
    Parallel (A.motion v).go := by
  cases v with
  | main i j => exact A.read_all tiny i j h.1 h.2
  | aux i j =>
    have t := (A.braced tiny).half i h.1 j h.2
    exact (vertical (A.read_all tiny (i+1) j h.1 h.2.le) (t.read tiny.1 tiny.sm)).1

end Scene
end VertexDecision.Trace.Build
