import VertexDecision.UniversalGuide
import VertexDecision.UniversalBarSocket

noncomputable section
namespace VertexDecision.Universal
open Flare Lock Lock.Plate Trace.Build
open VertexDecision.Array (Parallel)

variable {F : Type} {D : Board F} {M : F → Motion} {d k : ℝ} {a b : F}

def Rod (D : Board F) (d : ℝ) (a b : F) (k : ℝ) :=
  ∃ (z : ℤ) (w : Bar.Install D z) (u : Bar.Upper D z) (r : Bar.Mark z k) (j : F),
    d = Bar.units z ∧ Nonempty (Bar.Station w u r j) ∧
    D.joined (w.node .stem) a ∧ D.joined (u.node .stem) b ∧
    realPt (u.offset .stem) = realPt (w.offset .stem) + d • ((0,100) : V2)

theorem straight (p : Parallel (reduce d (M a)).go) :
    (M a).u = E ∧ (M a).v = N := by
  have l := Motion.direct p E
  have r := Motion.direct p N
  rw [Motion.vec_e] at l
  rw [Motion.vec_n] at r
  exact ⟨l,r⟩

theorem Rod.read (r : Rod D d a b k) (h : D.rigid M)
    (f : Parallel (scaledM d M a).go) (g : Parallel (scaledM d M b).go) :
    let z := (scaledM d M b).shift - (scaledM d M a).shift
    Socket.Test z.1 z.2 k := by
  obtain ⟨z,w,u,r,j,rfl,⟨station⟩,l,t,off⟩ := r
  obtain ⟨i,j'⟩ := straight (M:=M) (a:=a) f
  obtain ⟨m,n⟩ := straight (M:=M) (a:=b) g
  have l' := h.joined l
  have t' := h.joined t
  apply station.read h
  constructor
  · simp only [Bar.Install.frame,l',t',m,i]
  · simp only [Bar.Install.frame,l',t',n,j']
  have zero : Bar.point z (u.offset .stem) 0 = u.offset .stem := by
    apply Prod.ext <;> simp [Bar.point]
  have cancel : (Bar.units z)⁻¹ * Bar.units z = 1 := inv_mul_cancel₀ w.positive.ne'
  simp only [Bar.Install.chart,Bar.Install.frame,Bar.Upper.sight,zero,l',t',off]
  apply Prod.ext <;> simp [scaledM,reduce,Motion.go,world,place,Motion.back,localAt,
    dot2,i,j',m,n,E,N]
  · ring
  linear_combination 100*cancel

end VertexDecision.Universal
